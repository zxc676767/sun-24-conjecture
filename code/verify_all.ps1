$ErrorActionPreference = 'Stop'
$codeDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$buildDir = Join-Path ([System.IO.Path]::GetTempPath()) ("sun24_verify_" + [System.Guid]::NewGuid().ToString("N").Substring(0, 8))
New-Item -ItemType Directory -Force -Path $buildDir | Out-Null

try {
    Write-Host "=== [1/2] Compiling all 47 C programs with gcc -O2 -Wall -Wextra -Werror ==="
    $cFiles = Get-ChildItem -Path (Join-Path $codeDir "*.c") | Sort-Object Name
    if ($cFiles.Count -ne 47) {
        throw "Expected 47 .c files in $codeDir, found $($cFiles.Count)"
    }
    foreach ($f in $cFiles) {
        $exe = Join-Path $buildDir ($f.BaseName + ".exe")
        & gcc -O2 -Wall -Wextra -Werror $f.FullName -o $exe -lm
        if ($LASTEXITCODE -ne 0) {
            throw "Compilation failed for $($f.Name)"
        }
    }
    Write-Host "All 47 C programs compiled with 0 errors and 0 warnings."

    Write-Host "=== [2/2] Running automated verification suite ==="
    $noArgChecks = @(
        'allmod_jac_chk', 'almost_prime_sq_h1_chk', 'burgess_radial_poly_p3_chk', 'composite_k3_fkms_chk',
        'critical_typeII_sp12_chk', 'dispersion_vdc_chk', 'fixed_x1_tower_almostall_chk',
        'greaves_chen_p2_sq_chk', 'higher_bt_iterated_chk', 'p2_sq_collision_chk',
        'p2_sq_o7_monodromy_chk', 'p3_k3_q_vdc_chk', 'pk3_wf_p3_chk',
        'quartic_multivar_poly_p3_chk', 'radial_p3_short_chk', 'radial_sp12_monodromy_chk',
        'ray12_circle_chk', 'square_kloosterman_chk',
        'tworay_compression_chk', 'ultrasmall_x_slice_chk', 'why24_chk', 'consts', 'sieve_chk',
        'p4_sieve_chk', 'rolerev_chk', 'sing_chk', 'circle_exp_chk', 'full_sing_chk',
        'deligne_23_chk', 'k3_35_chk', 'sparse_add_chk', 'thin_shell_sparse_chk',
        'bt_star', 'hrstar_var_chk', 'tensor_monodromy_chk', 'salie_id',
        'kprod_chk', 'kl112', 'zonal_pos_chk'
    )
    foreach ($b in $noArgChecks) {
        Write-Host "-> Running $b ..."
        & (Join-Path $buildDir "$b.exe") | Out-Null
        if ($LASTEXITCODE -ne 0) { throw "$b failed with exit code $LASTEXITCODE" }
    }

    Write-Host "-> Running seg24 [1, 100000) ..."
    & (Join-Path $buildDir "seg24.exe") 1 100000 | Out-Null
    if ($LASTEXITCODE -ne 0) { throw "seg24 failed" }

    Write-Host "-> Running seg24_pos --check-5sq and [1, 100001) --check-sieve ..."
    & (Join-Path $buildDir "seg24_pos.exe") --check-5sq | Out-Null
    if ($LASTEXITCODE -ne 0) { throw "seg24_pos --check-5sq failed" }
    & (Join-Path $buildDir "seg24_pos.exe") 1 100001 --check-sieve | Out-Null
    if ($LASTEXITCODE -ne 0) { throw "seg24_pos --check-sieve failed" }

    Write-Host "-> Running twin, horiz, vert, harm, tube, thin3 ..."
    & (Join-Path $buildDir "twin.exe") 200000 | Out-Null; if ($LASTEXITCODE -ne 0) { throw "twin failed" }
    & (Join-Path $buildDir "horiz.exe") 2000 | Out-Null; if ($LASTEXITCODE -ne 0) { throw "horiz failed" }
    & (Join-Path $buildDir "vert.exe") 101 | Out-Null; if ($LASTEXITCODE -ne 0) { throw "vert failed" }
    & (Join-Path $buildDir "harm.exe") 100003 60 | Out-Null; if ($LASTEXITCODE -ne 0) { throw "harm failed" }
    & (Join-Path $buildDir "tube.exe") 100000 3 | Out-Null; if ($LASTEXITCODE -ne 0) { throw "tube failed" }
    & (Join-Path $buildDir "thin3.exe") 100000 100 | Out-Null; if ($LASTEXITCODE -ne 0) { throw "thin3 failed" }

    Write-Host "=== ALL 47 PROGRAMS COMPILED AND PASSED VERIFICATION SUCCESSFULLY ==="
}
finally {
    Remove-Item -Recurse -Force $buildDir -ErrorAction SilentlyContinue
}
