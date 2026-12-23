import CodexBDiametroProtegido

/- Codex B · El nivel de salida de un padre y el nivel de entrada
   del siguiente determinan la posibilidad de un paso protegido. -/
namespace CodexBCincoNiveles
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (P Padre)
open CodexBNudoDeV (En dentro cuatro)
open CodexBOncePasosDeV (toma)
set_option maxHeartbeats 12000000
variable {r s x a b g : ℕ}

def nivel (g : ℕ) :=
  if g%9=4 ∨ g%9=7 then 4 else
  if g%27=5 ∨ g%27=11 ∨ g%27=14 ∨ g%27=20 then 3 else
  if g%81=8 ∨ g%81=17 ∨ g%81=62 ∨ g%81=71 then 2 else
  if g%81=10 ∨ g%81=19 ∨ g%81=37 ∨ g%81=46 ∨ g%81=73 then 1 else 0

def bloqueo (r : ℕ) := if peso 16 r=11 then nivel (iterar 16 r) else 0
def entrada (s : ℕ) :=
  if s%9≠6 ∨ (s+1)%64=0 then 4 else if (s+1)%32=0 then 3 else
  if (s+1)%16=0 then 2 else if (s+1)%8=0 then 1 else 0
def admite (r s : ℕ) := bloqueo r≤entrada s

def elige (p i : ℕ) := match p with
  | 11 => toma i 303 1823 235 927 297
  | 12 => toma i 683 1223 25 583 59
  | 13 => toma i 2 28 74 385 179
  | 14 => toma i 8 1459 917 1154 532
  | 15 => toma i 32 280 725 1416 1621
  | _ => toma i 128 908 168 208 853

def mascara : ℕ := 0x100000022000c040000800000000100120020020000000000808b0000000002000000084180804810000002022022400000400010000000112000000000000000080020000904800000000404080880000102002000022c000000000000801100000000001004000000800800101040000004004045800800100001000224208000204000000000100120000000000000200908900004000200000004841000140000020000000004044000000000000121120000001000000100800101020020020000000000808808800004020220224000040000000000000040201200004000000808100001000004004004844800000001000000020008000240200000000001020020000000000000908b
def corta : ℕ := 0x1040004108800301020028020000004004808808a0000402022022c004040800808001121060201224004000808808900001100004005004844800020001000000024208000a41200100000101020220000040800800908b
def posibles : ℕ := 0x16cb4982db61b05a6db6
def serie (x : ℕ) := mascara.testBit (x%2187)
def previo (x : ℕ) := corta.testBit (x%729)
def once (g : ℕ) := posibles.testBit (g%81)
def resto (x : ℕ) := x%729=108 ∨ x%729=649 ∨ x%729=84 ∨ x%729=106
def especial (x : ℕ) := resto x ∧ x%19683≠16146 ∧ x%19683≠18145 ∧
    x%19683≠3729 ∧ x%19683≠5209
instance (x : ℕ) : Decidable (resto x) := by unfold resto;infer_instance
instance (x : ℕ) : Decidable (especial x) := by unfold especial;infer_instance
def huella (g : ℕ) := 330+729*((g%81+81-927%81)*74%81)

theorem corta_cubre : (List.range 2187).all (fun x=> !(serie x) || previo x)=true := by
  decide +kernel
theorem corta_de_serie (f : serie x=true) : previo x=true := by
  have e := List.all_eq_true.mp corta_cubre (x%2187) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have t : serie (x%2187)=true := by unfold serie at *;rwa [Nat.mod_mod]
  rwa [t,Bool.not_true,Bool.false_or,previo,Nat.mod_mod_of_dvd _ (by decide : 729∣2187)] at e

attribute [local irreducible] T iterar peso QuinceMenos.pendientes
theorem cota (g : ℕ) : nivel g≤4 := by unfold nivel;split_ifs <;> decide
theorem limitada (r : ℕ) : bloqueo r≤4 := by unfold bloqueo;split;exact cota _;decide
theorem limite (s : ℕ) : entrada s≤4 := by unfold entrada;split_ifs <;> decide
theorem fase (g : ℕ) : nivel (g%81)=nivel g := by
  simp only [nivel,Nat.mod_mod,Nat.mod_mod_of_dvd _ (by decide : 9∣81),
    Nat.mod_mod_of_dvd _ (by decide : 27∣81)]

theorem recibida (a : En s x) (f : s%9=6) (l : b≤4) :
    b≤entrada s ↔ (x+1)%2^(b+2)=0 := by
  have d := a.2
  have h := cuatro a
  unfold entrada
  interval_cases b <;> split_ifs <;> omega

theorem libre (a : s%9≠6) : admite r s := by
  rw [admite,entrada,ite_eq_left (Or.inl a)];exact limitada _

theorem alto (a : peso 16 r≠11) : admite r s := by
  rw [admite,bloqueo,ite_eq_right a];omega

end CodexBCincoNiveles
#print axioms CodexBCincoNiveles.corta_de_serie
#print axioms CodexBCincoNiveles.recibida
#print axioms CodexBCincoNiveles.libre
