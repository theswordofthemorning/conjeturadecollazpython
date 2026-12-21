import EntreMapas

/-!
  Cualquier origen de las dos progresiones. Se permite duración cero
  para el vecino. En ese caso ya difiere al comenzar el segundo reloj.
-/
namespace SalidasJuntas
open Salidas
open PuenteFases (referencia peso traslado)

/-- Las lecturas coinciden en todos los índices anteriores a d. -/
def Sigue (d x g : ℕ) : Prop :=
  ∀ i < d, iterar i x % 2 = referencia i g % 2

theorem sigue (d x g : ℕ) : Sigue d x g ↔ 2^d ∣ x+g := by
  induction d generalizing x g with
  | zero => simp [Sigue]
  | succ d ih =>
    have hr : Sigue (d+1) x g ↔
        x%2=g%2 ∧ Sigue d (T x) (PuenteFases.F g) := by
      constructor
      · exact fun h => ⟨h 0 (by omega),fun i hi => h (i+1) (by omega)⟩
      · rintro ⟨h,hs⟩ (_|i) hi
        · exact h
        · exact hs i (by omega)
    rw [hr,ih,pow_succ']
    have hp : 0<2 := by decide
    by_cases he : x%2=g%2
    · rw [and_iff_right he]
      rcases Nat.mod_two_eq_zero_or_one x with h|h
      · have eq : x+g=2*(T x+PuenteFases.F g) := by
          unfold T PuenteFases.F
          split <;> split <;> omega
        rw [eq,Nat.mul_dvd_mul_iff_left hp]
      · have eq : 3*(x+g)=2*(T x+PuenteFases.F g) := by
          unfold T PuenteFases.F
          split <;> split <;> omega
        have hc : Nat.Coprime (2*2^d) 3 := by
          rw [← pow_succ']
          exact (show Nat.Coprime 2 3 by decide).pow_left _
        constructor
        · intro hv
          apply hc.dvd_of_dvd_mul_left
          rw [eq]
          exact Nat.mul_dvd_mul_left _ hv
        · intro hv
          have hd := dvd_mul_of_dvd_right hv 3
          rw [eq,Nat.mul_dvd_mul_iff_left hp] at hd
          exact hd
    · have hd : ¬ 2*2^d ∣ x+g := fun h => by
        have := dvd_trans (show 2 ∣ 2*2^d by exact dvd_mul_right ..) h
        omega
      simp [he,hd]

def Par (n D c : ℕ) : Prop :=
  iterar 3 n + 5 = 16*D ∧ iterar 7 (n-1) + 1 = 3^c*D

theorem rama31 (u : ℕ) : Par (31+128*u) (7+27*u) 1 := by
  unfold Par
  rw [show 31+128*u-1=30+2^7*u by omega,
      show 31+128*u=31+2^3*(16*u) by omega,
      (Reinicios.alzar ..).1,(Reinicios.alzar 7 ..).1,
      show iterar 3 31=107 by decide +kernel,show iterar 7 30=20 by decide +kernel,
      show Reinicios.peso 3 31=3 by decide +kernel,
      show Reinicios.peso 7 30=4 by decide +kernel]
  constructor <;> omega

theorem rama123 (u : ℕ) : Par (123+128*u) (9+9*u) 2 := by
  unfold Par
  rw [show 123+128*u-1=122+2^7*u by omega,
      show 123+128*u=123+2^3*(16*u) by omega,
      (Reinicios.alzar ..).1,(Reinicios.alzar 7 ..).1,
      show iterar 3 123=139 by decide +kernel,show iterar 7 122=80 by decide +kernel,
      show Reinicios.peso 3 123=2 by decide +kernel,
      show Reinicios.peso 7 122=4 by decide +kernel]
  constructor <;> omega

theorem exactas (n : ℕ) (hn : n%4=3) :
    Sigue 4 (iterar 3 n) 5 ↔ n%128=31 ∨ n%128=123 := by
  rw [sigue]
  by_cases e : n%8=7
  · have h : iterar 3 n + 5 = 31 + 27*(n/8) := by
      have hn' : n=7+2^3*(n/8) := by omega
      conv => lhs; rw [hn',(Reinicios.alzar ..).1]
      rw [show iterar 3 7=26 by decide +kernel,
          show Reinicios.peso 3 7=3 by decide +kernel]
      omega
    rw [h]
    omega
  · have h : iterar 3 n + 5 = 9 + 9*(n/8) := by
      have hn' : n=3+2^3*(n/8) := by omega
      conv => lhs; rw [hn',(Reinicios.alzar ..).1]
      rw [show iterar 3 3=4 by decide +kernel,
          show Reinicios.peso 3 3=2 by decide +kernel]
      omega
    rw [h]
    omega

theorem reloj {n D c : ℕ} (p : Par n D c) (h : ℕ) :
    (Sigue (4+h) (iterar 3 n) 5 ↔ 2^h ∣ D) ∧
    (Sigue h (iterar 7 (n-1)) 1 ↔ 2^h ∣ D) := by
  rw [sigue,sigue,p.1,p.2,pow_add]
  have hc := ((show Nat.Coprime 2 3 by decide).pow_left h).pow_right c
  exact ⟨Nat.mul_dvd_mul_iff_left (by decide : 0 < 16),
     ⟨hc.dvd_of_dvd_mul_left,fun hd => dvd_mul_of_dvd_right hd _⟩⟩

theorem desfase {n D c h q : ℕ} (p : Par n D c) (e : D = 2^h*q) (hq : q%2=1) :
    Sigue (4+h) (iterar 3 n) 5 ∧ Sigue h (iterar 7 (n-1)) 1 ∧
    ¬Sigue (4+h+1) (iterar 3 n) 5 ∧ ¬Sigue (h+1) (iterar 7 (n-1)) 1 := by
  have h1 : 2^h ∣ D := ⟨q,e⟩
  have h2 : ¬2^(h+1) ∣ D := by
    rw [pow_succ, e, Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^h)]
    omega
  rw [Nat.add_assoc 4 h 1]
  exact ⟨(reloj p h).1.mpr h1,(reloj p h).2.mpr h1,
    mt (reloj p (h+1)).1.mp h2,mt (reloj p (h+1)).2.mp h2⟩

theorem unos (h : ℕ) : referencia h 1 = 1 ∧ peso h 1 = h := by
  induction h with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih =>
    rw [referencia,peso,show PuenteFases.F 1 = 1 by decide +kernel,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem cinco (k : ℕ) : peso k 5 + k/3 = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 | 2 => decide +kernel
    | i+3 =>
      have h : peso (i+3) 5 = peso i 5 + 2 := rfl
      rw [h]
      have := ih i (by omega)
      omega

theorem salida {n D c h q : ℕ} (p : Par n D c) (e : D = 2^h*q) :
    iterar (7+h) n + referencia (4+h) 5 = 3^(4+h-(4+h)/3)*q ∧
    iterar (7+h) (n-1) + 1 = 3^(h+c)*q := by
  have ha : iterar 3 n + 5 = 2^(4+h)*q := by
    rw [p.1,e,pow_add,mul_assoc]
    rfl
  have hb : iterar 7 (n-1) + 1 = 2^h*(3^c*q) := by rw [p.2,e];ring
  have hp : peso (4+h) 5=4+h-(4+h)/3 := by have := cinco (4+h); omega
  have h1 := traslado _ _ _ _ (by decide : 0 < 5) ha
  have h2 := traslado _ _ _ _ (by decide : 0 < 1) hb
  rw [hp] at h1
  rw [(unos h).1,(unos h).2,← mul_assoc,← pow_add] at h2
  constructor
  · rw [show 7+h=3+(4+h) by omega, sumar]
    exact h1
  · rw [sumar]
    exact h2

#print axioms sigue
#print axioms rama31
#print axioms rama123
#print axioms exactas
#print axioms desfase
#print axioms salida
end SalidasJuntas
