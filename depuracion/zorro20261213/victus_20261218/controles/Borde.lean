import Revision

/- Control del límite de la criba en el padre 212383.
   El salto de t conserva tanto el resto ternario como la decisión del lado.
   Las entradas de perfil_30.txt y de la tabla ternaria se cotejan por separado. -/
namespace Borde
open Salidas QuinceMenos IdentidadBase
set_option exponentiation.threshold 9000
set_option maxRecDepth 80000
set_option maxHeartbeats 0

def t0 : Nat := 0x1018597b6d91eeae3daecfd06c2c302a46590c3c2471381010e30517d61f440c740154d985c3adee249e5a6c6e0a2abd78fbd17afa5a59313aee0d4fc1cf3626fd1356d45b8dbb9927b433bccc373d901b0f7c89297025301d53927c00a63b67c433da64d8873ca94158a4473ab809f634f44c3f31c84075dc59c2fdd531c197b7f892efcc36dedae3bd545bbd1634d0c84a72f92f6d3a9f9f3df1c5f089429847e1efffa343e47f8dfe309299f7fcbc667a9322d9e6b1248c39bcd7507a0bbbc4cf3bb39b51272f04e700aebdafbc957679949bd539e52a790806d71bf1870c32860999b7fc4603f56c70a11f40b8150f716fecf4847acaa10850d4af29b66faf2c4d64326b66a228e0f93d7c20d5d134afdb4a376937a28f5b0e196199fc0e85c7024d1681c4053d339e17764ded14555b603a87933ae5e9bd00bfc23fad58aea30cc5065b2cce22899f153fe82b3bff13b93ca70919585a49a77fda92b84e0874b7591fd7a8e53a617851a3db92ba279289522202f56a97170aa5ef31f1afbe104b56dd3c8aeb4cebf65c2b5527366b0f5319e13c339c3dec39524b723d9e88aaea0d485ba6e3bbd986dfcd941b16e2b17bdb48bc945a59eea55cb1a01ca7ea07bbbd691361302d9ab7fe1f8e0a0739843d0269f1b89f0d7b0aa17eb359d5dbef371f98c48e7dd2ca27b021f36baf839c73322870820bca911fe089e26a153c93cc4a1baa206d7d95bf5b082e0e24d98baf0163472131320d10200e0af3fe8e8a66db809977fbcfa17045be6857d04b9de52608896efd39d072d4ee0e0d2c3dda7757ec0ab51a37cdd82d56a5be5c81296158df787d4b631298ac827ac6edf4279f1d637aec4b72fb08f74f3a68210f87a265ebc5e570061ca72c9d4d1918b8887c4cdc0debe088679537f3f31698b3e8a3195917b416242aed9101e933616b5edd4b573bf1c23d751962b61bb47c3f8a922452e2045892268b2150458337153cf281816dd24dd9d7861eb0114d90f6128c7726592fc0193007211984bf3b9602afdd8276b524939fe529bb9d9832cb96ae5851c75f8778f6a391f3dc26b54e02e8191b4f7cff8bf54be2561b02e877d086cf27b961a5d2b5700c07faa1bfcfefde578e719d6e0618f418741787527d05189389b2b0c45c2d8d6682580063a3fcde6f9a74a94a39a176ee7c4c1ea37d3c380cbc8413346c8674e300a757876a2a52ed1d950dc7407402cfae630c4ea3d6061be9c22ea8c8bddfd49b8e31fbacdae5f593a7aa07455ae3ecaef7662a4b86f542a2a3b3fcfc083bbe55d86b7d920c46def87c5e9e084b4810ebe61505d3084e9c6fddc97e9ea231c1f66d2fe517f9a338cb43125d7b3fe76dd1906f68e1ce553899b037687a3820b6bdbe88e61b4fdbb4c347740fc274f347ccd9a651f8f2626df7ab58aaeff89bd0c966929f25e
def k0 : Nat := 2242276023993
def salto := 3^14 * 2^8178
def parametro (v : Nat) := t0 + salto*v
def coordenada (t : Nat) := 191362+531441*t
def alto (v : Nat) := k0 + (531441 * 3^14)*v

theorem coordenadaExacta (v : Nat) :
    coordenada (parametro v) = 2^8176 * (1+4*alto v) := by
  have a : coordenada t0 = 2^8176 * (1+4*k0) := by decide +kernel
  unfold coordenada at *
  unfold parametro salto alto
  rw [Nat.mul_add 531441 t0, ← Nat.add_assoc, a, Nat.mul_add 4 k0, ← Nat.add_assoc,
      Nat.mul_add (2^8176) (1+4*k0)]
  congr 1
  rw [show 2^8178=2^8176*4 by decide +kernel]
  ac_rfl

theorem creciente {i j : Nat} (h : i < j) : parametro i < parametro j :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (by decide +kernel : 0 < salto)) _

theorem restos (v : Nat) :
    parametro v % 3^14 = 414 ∧ parametro v % 16384 = 12894 ∧
    coordenada (parametro v) % 131072 = 0 ∧
    coordenada (parametro v) % 131072 ∉ Ramas.lista := by
  have aa : t0 % 3^14 = 414 ∧ t0 % 16384 = 12894 ∧ salto % 3^14 = 0 ∧
      salto % 16384 = 0 ∧ 2^8176 % 131072 = 0 ∧ 0 ∉ Ramas.lista := by decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := aa
  have z : coordenada (parametro v) % 131072 = 0 := by
    rw [coordenadaExacta, Nat.mul_mod, e, Nat.zero_mul, Nat.zero_mod]
  refine ⟨?_,?_, z, z.symm ▸ f⟩
  · unfold parametro
    rw [Nat.add_mod, Nat.mul_mod, a, c, Nat.zero_mul, Nat.zero_mod, Nat.add_zero]
  · unfold parametro
    rw [Nat.add_mod, Nat.mul_mod, b, d, Nat.zero_mul, Nat.zero_mod, Nat.add_zero]

theorem prefijo (t i : Nat) (hi : i ≤ 16) : n t ≤ iterar i (n t) := by
  have h : (List.range 17).all (fun j => decide
    (212383 ≤ iterar j 212383 ∧ 2^j ≤ 3^(Reinicios.peso j 212383))) = true := by decide +kernel
  have e := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))
  let b := 2^(16-i)*(9*t)
  have paso : 2^i*b = 589824*t := by
    unfold b
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hi, ← Nat.mul_assoc]
  have f := (Reinicios.alzar i 212383 b).1
  have le := Nat.mul_le_mul_right b e.2
  rw [paso] at f le
  unfold n
  rw [f]
  exact Nat.add_le_add e.1 le

theorem noBaja (v i : Nat) (hi : i ≤ 8192) :
    n (parametro v) ≤ iterar i (n (parametro v)) := by
  by_cases h : i ≤ 16
  · exact prefijo _ i h
  let t := parametro v
  let j := i-16
  let b := 2^(8176-j)*(3*(1+4*alto v))
  have hj : j ≤ 8176 := by unfold j; omega
  have ini : X t+1 = 3*coordenada t := by unfold X coordenada; omega
  have eq : X t+1 = 2^j*b := by
    rw [ini,coordenadaExacta]
    unfold b
    rw [← Nat.mul_assoc (2^j), ← Nat.pow_add, Nat.add_sub_of_le hj, Nat.mul_left_comm]
  have it := repetir vuelta1 j (X t) b eq
  rw [Nat.one_mul] at it
  have le := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j)
  have g : X t ≤ iterar j (X t) := by omega
  rw [show i=16+j by unfold j; omega, sumar, entrada]
  exact Nat.le_trans (by rw [← entrada]; exact prefijo _ _ (by decide)) g

theorem filtro (v : Nat) :
    Cota.criba 212383 (parametro v % 2^8176) = true := by
  have hr : 212383 ∈ pendientes := by decide +kernel
  cases hv : Cota.criba 212383 (parametro v % 2^8176) with
  | true => rfl
  | false =>
    obtain ⟨i,hi,he⟩ := Cota.cae hr hv
    exact (Nat.not_lt_of_le (noBaja v i hi) he).elim

theorem lado (v : Nat) : iterar 8192 (n (parametro v)) % 4 = 2 := by
  let t := parametro v
  have ini : X t+1 = 3*coordenada t := by unfold X coordenada; omega
  rw [coordenadaExacta, Nat.mul_left_comm] at ini
  have it := repetir vuelta1 8176 (X t) (3*(1+4*alto v)) ini
  rw [Nat.one_mul, ← Nat.mul_assoc] at it
  have a : (3^8176*3)%4 = 3 := by decide +kernel
  have b : (iterar 8176 (X t) + 1)%4 = 3 := by
    rw [it, Nat.mul_mod, a, show (1+4*alto v)%4 = 1 by omega]
  rw [show 8192=16+8176 by decide, sumar, entrada]
  change iterar 8176 (X t) % 4 = 2
  omega

#print axioms coordenadaExacta
#print axioms creciente
#print axioms restos
#print axioms prefijo
#print axioms noBaja
#print axioms filtro
#print axioms lado
end Borde
