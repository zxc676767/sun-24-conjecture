#!/bin/sh
set -eu

CODE_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
BUILD_DIR=$(mktemp -d "${TMPDIR:-/tmp}/sun24_verify.XXXXXX")
trap 'rm -rf "$BUILD_DIR"' EXIT

echo "=== [1/2] Compiling all 47 C programs with gcc -O2 -Wall -Wextra -Werror ==="
count=0
for src in "$CODE_DIR"/*.c; do
    base=$(basename "$src" .c)
    gcc -O2 -Wall -Wextra -Werror "$src" -o "$BUILD_DIR/$base" -lm
    count=$((count + 1))
done
if [ "$count" -ne 47 ]; then
    echo "Expected 47 .c files, found $count" >&2
    exit 1
fi
echo "All 47 C programs compiled with 0 errors and 0 warnings."

echo "=== [2/2] Running automated verification suite ==="
for b in allmod_jac_chk almost_prime_sq_h1_chk burgess_radial_poly_p3_chk composite_k3_fkms_chk \
         critical_typeII_sp12_chk dispersion_vdc_chk fixed_x1_tower_almostall_chk \
         greaves_chen_p2_sq_chk higher_bt_iterated_chk p2_sq_collision_chk \
         p2_sq_o7_monodromy_chk p3_k3_q_vdc_chk pk3_wf_p3_chk \
         quartic_multivar_poly_p3_chk radial_p3_short_chk radial_sp12_monodromy_chk \
         ray12_circle_chk square_kloosterman_chk \
         tworay_compression_chk ultrasmall_x_slice_chk why24_chk consts sieve_chk \
         p4_sieve_chk rolerev_chk sing_chk circle_exp_chk full_sing_chk \
         deligne_23_chk k3_35_chk sparse_add_chk thin_shell_sparse_chk \
         bt_star hrstar_var_chk tensor_monodromy_chk salie_id \
         kprod_chk kl112 zonal_pos_chk; do
    echo "-> Running $b ..."
    "$BUILD_DIR/$b" >/dev/null
done

echo "-> Running seg24 [1, 100000) ..."
"$BUILD_DIR/seg24" 1 100000 >/dev/null

echo "-> Running seg24_pos --check-5sq and [1, 100001) --check-sieve ..."
"$BUILD_DIR/seg24_pos" --check-5sq >/dev/null
"$BUILD_DIR/seg24_pos" 1 100001 --check-sieve >/dev/null

echo "-> Running twin, horiz, vert, harm, tube, thin3 ..."
"$BUILD_DIR/twin" 200000 >/dev/null
"$BUILD_DIR/horiz" 2000 >/dev/null
"$BUILD_DIR/vert" 101 >/dev/null
"$BUILD_DIR/harm" 100003 60 >/dev/null
"$BUILD_DIR/tube" 100000 3 >/dev/null
"$BUILD_DIR/thin3" 100000 100 >/dev/null

echo "=== ALL 47 PROGRAMS COMPILED AND PASSED VERIFICATION SUCCESSFULLY ==="
