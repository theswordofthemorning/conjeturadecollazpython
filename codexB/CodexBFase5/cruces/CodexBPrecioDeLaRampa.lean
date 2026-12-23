import CodexBProlongaLaAltura
import CodexBBandaDeDosCasillas

/- Codex B · Se comparan los dos enteros, incluido el término
   independiente. El plazo de la V no entra en el umbral de tamaño. -/
namespace CodexBPrecioDeLaRampa
open Salidas (T iterar)
open Reinicios (peso)
open CodexBUltimoBrazo (V)
open CodexBGiroDeDosCasillas (altura razon razon_ley)
open CodexBBandaDeDosCasillas (dentro)
open CodexBProlongaLaAltura (altas rampa coste minimo subida cita extiende supera)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {j y x a b n : ℕ} {L U q : ℝ}
set_option maxHeartbeats 2000000

theorem cota (h : altas j y) (f : rampa j a b y x) (o : x%2=1) :
    3^(peso j y+a)*y≤2^(j+a+b)*V x ∧
    2^(j+a+b)*V x≤3^(peso j y+a)*(y+j+1) := by
  have m := BasesPadres.cota (j+a+b) y
  obtain ⟨g,w,_⟩ := cita f o
  rw [g,w] at m
  refine ⟨m,?_⟩
  unfold rampa at f
  calc
    _ = 2^j * (2^a * (2^b*V x)) := by rw [pow_add,pow_add];ring
    _ ≤ 2^j * (2^a * (2^b*V x+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 3^a * (2^j*(iterar j y+1)) := by rw [←f];ring
    _ ≤ 3^a * (3^peso j y*(y+j+1)) := Nat.mul_le_mul_left _ (coste h)
    _ = _ := by rw [pow_add];ring

theorem altura_uno (h : altas j y) : 1≤altura j (peso j y) :=
  (one_le_div (by positivity : (0:ℝ)<2^j)).mpr (by exact_mod_cast minimo h)

theorem banda (h : altas j y) (f : rampa j a b y x) (o : x%2=1) :
    razon j (peso j y) a b * y ≤ (x:ℝ)+1/3 ∧
    (x:ℝ)+1/3 ≤ razon j (peso j y) a b * (y+j+1) := by
  obtain ⟨d,e⟩ := cota h f o
  unfold V at d e
  have t : (3:ℝ)^(peso j y+a)*y≤2^(j+a+b)*(3*x+1) := by exact_mod_cast d
  have v : (2:ℝ)^(j+a+b)*(3*x+1)≤3^(peso j y+a)*(y+j+1) := by exact_mod_cast e
  rw [razon_ley]
  constructor
  · field_simp
    linarith
  field_simp
  linarith

theorem positivo (p : 2/3≤L) (d : L<U) (v : dentro L U (razon j (peso j y) a b)) :
    2^(j+a+b+1)<3^(peso j y+a) := by
  have t : (2:ℝ)/3<razon j (peso j y) a b := by have := v.1;linarith
  rw [razon_ley] at t
  field_simp at t
  have w : (2:ℝ)^(j+a+b+1)<3^(peso j y+a) := by rw [pow_succ];linarith
  exact_mod_cast w

def grande (j y : ℕ) (L U : ℝ) := 3*((j:ℝ)+1)<(U-L)*y

theorem orden (d : L<U) (u : U≤1) (t : grande j y L U)
    (v : dentro L U q) (m : q*y≤(x:ℝ)+1/3) (e : (x:ℝ)+1/3≤q*(y+j+1)) :
    L*y < (x:ℝ) ∧ (x:ℝ)<U*y := by
  have h : (0:ℝ)≤y := by positivity
  have l : (0:ℝ)≤j := by positivity
  have g := mul_le_mul_of_nonneg_right v.1.le h
  have k := mul_le_mul_of_nonneg_right v.2.le h
  have w : q≤1 := by have := v.2;linarith
  have r := mul_le_mul_of_nonneg_right w (by positivity : (0:ℝ)≤(j:ℝ)+1)
  unfold grande at t
  constructor <;> linarith

theorem temprano (p : 2/3≤L) (d : L<U) (u : U≤1)
    (h : altas j y) (f : rampa j a b y x) (o : x%2=1) (t : grande j y L U)
    (v : dentro L U (razon j (peso j y) a b)) :
    L*y < (x:ℝ) ∧ (x:ℝ)<U*y ∧ x<y ∧
    altas (j+a+b+1) y ∧ ∀ i, 0 < i → i≤j+a+b+1 → y < iterar i y := by
  obtain ⟨l,k⟩ := orden d u t v (banda h f o).1 (banda h f o).2
  have c : (x:ℝ)<y := k.trans_le (by simpa using mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ)≤y))
  have b1 : x<y := by exact_mod_cast c
  have r := extiende h f (positivo p d v)
  exact ⟨l,k,b1,r,supera r (by omega)⟩

end CodexBPrecioDeLaRampa
#print axioms CodexBPrecioDeLaRampa.cota
#print axioms CodexBPrecioDeLaRampa.banda
#print axioms CodexBPrecioDeLaRampa.temprano
