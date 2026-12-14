/- Paso de sitios a orígenes en la prueba de VENTANA_FAMILIAS.md.
   Las estimaciones de recuento son escritas. -/
import MapaFamilias

namespace VentanaFamilias
open Salidas MapaFamilias

def Alcanza (a y : Nat) : Prop := ∃ j, iterar j a = y

def Libre (F : Nat → Prop) (m h : Nat) : Prop :=
  ∀ a, 0 < a → F a → a < m → ∀ i, i ≤ h → ¬ Alcanza a (iterar i m)

def Minimo (F : Nat → Prop) (m y : Nat) : Prop :=
  0 < m ∧ F m ∧ Alcanza m y ∧
  ∀ a, 0 < a → F a → Alcanza a y → m ≤ a

def SinOrigen (u y : Nat) : Prop :=
  ∀ a, 0 < a → a ≤ u → ¬ Alcanza a y

def SinCorto (u h y : Nat) : Prop :=
  ∀ a, 0 < a → a ≤ u → ∀ j, j ≤ h → iterar j a ≠ y

theorem minimo_libre {F : Nat → Prop} {m y t h : Nat}
    (hm : Minimo F m y) (ht : iterar t m = y) (hh : h ≤ t) :
    Libre F m h := by
  rintro a ha hf hl i hi ⟨j,hj⟩
  have h1 := hm.2.2.2 a ha hf ⟨j+(t-i), by
    rw [sumar, hj, ← sumar, show i+(t-i)=t by omega, ht]⟩
  omega

theorem llegada_tardia {F : Nat → Prop} {m u U h y t : Nat}
    (hm : Minimo F m y) (ht : iterar t m = y) (hb : m ≤ U)
    (hl : SinOrigen u y) (hc : SinCorto U h y) :
    u < m ∧ h < t ∧ Libre F m h := by
  have h1 : u < m := by
    apply Nat.lt_of_not_ge; intro h
    exact hl m hm.1 (by omega) ⟨t,ht⟩
  have h2 : h < t := by
    apply Nat.lt_of_not_ge; intro h
    exact hc m hm.1 hb t (by omega) ht
  exact ⟨h1,h2,minimo_libre hm ht (by omega)⟩

theorem multiplicidad {a y z t j L u : Nat}
    (hy : iterar t a = y) (hz : iterar j a = z)
    (hp : 0 < iterar L y) (hu : iterar L y ≤ u)
    (hl : SinOrigen u z) : j < t+L := by
  apply Nat.lt_of_not_ge; intro h
  apply hl (iterar L y) hp hu
  exact ⟨j-(t+L), by rw [← hy, ← sumar, ← sumar, show t+(L+(j-(t+L)))=j by omega, hz]⟩

theorem ultimo_paso {a y t j L u : Nat}
    (hy : iterar t a = y)
    (hu : iterar L y ≤ u)
    (hl : ∀ i, 0 < i → i ≤ j → u < iterar i a) (hL : 0 < L) :
    j < t+L := by
  apply Nat.lt_of_not_ge; intro h
  have he := hl (t+L) (by omega) (by omega)
  rw [sumar,hy] at he
  omega

theorem ultimo {a y t u U h : Nat} (ha : 0 < a) (hu : a ≤ u) (hU : u ≤ U)
    (hy : iterar t a = y) (hc : SinCorto U h y)
    (hl : ∀ i, 0 < i → i ≤ t → u < iterar i a) :
    h < t ∧ ∀ i, 0 < i → i ≤ h → a < iterar i a := by
  have ht : h < t := by
    apply Nat.lt_of_not_ge; intro h1
    exact hc a ha (by omega) t (by omega) hy
  refine ⟨ht, ?_⟩
  intro i h1 h2
  exact Nat.lt_of_le_of_lt hu (hl i h1 (by omega))

theorem cota_origen (a j : Nat) : a ≤ 2^j * iterar j a := by
  induction j generalizing a with
  | zero => simp [iterar]
  | succ j ih =>
    have h : a ≤ 2*T a := by unfold T; split <;> omega
    rw [iterar, Nat.pow_succ', Nat.mul_assoc]
    exact Nat.le_trans h (Nat.mul_le_mul_left 2 (ih (T a)))

theorem los_96 (mapa : Mapa) {z u : Nat} (hz : z%3 ≠ 0) (hu : 2^35*z ≤ u)
    (r : Nat) (hr : 1 ≤ r) (hs : r ≤ 96) :
    ∃ k j, j ≤ 35 ∧ familia r k ≤ u ∧ iterar j (familia r k) = z := by
  obtain ⟨k,j,hj,he⟩ := mapa r hr hs z hz
  have h := cota_origen (familia r k) j
  rw [he] at h
  have hp : (2:Nat)^j ≤ 2^35 := Nat.pow_le_pow_right (by decide) hj
  exact ⟨k,j,hj,Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_right z hp) hu),he⟩

end VentanaFamilias
#print axioms VentanaFamilias.llegada_tardia
#print axioms VentanaFamilias.multiplicidad
#print axioms VentanaFamilias.ultimo_paso
#print axioms VentanaFamilias.ultimo
#print axioms VentanaFamilias.los_96
