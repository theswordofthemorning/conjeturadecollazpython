import CodexBCitaEnBloque

/- Codex B · Cota entera para el coeficiente central y su
   consecuencia sobre el gasto de cada bloque de reuniones.
   A L=2q² basta cobrar L pasos a cada fallo para que el
   promedio del bloque sea al menos q. -/
namespace CodexBMediaBinomial
open Finset Salidas Reinicios CodexBPendientesImpares CodexBCitaEnBloque
open CodexBPendientePorCita
attribute [local irreducible] T iterar peso
variable {x y a b d e n M q K L N : ℕ} {f : ℕ → ℕ}

def bits (q : ℕ) := 2*q^2

theorem central (p : 0<n) : (4^n)^2≤4*n*(n.centralBinom)^2 := by
  induction n, p using Nat.le_induction with
  | base => decide +kernel
  | succ n _ ih =>
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(n+1)^2)
    calc
      _ = (n+1)^2*16*(4^n)^2 := by rw [pow_succ (4:ℕ)];ring
      _ ≤ (n+1)^2*16*(4*n*n.centralBinom^2) := Nat.mul_le_mul_left _ ih
      _ ≤ 4*(n+1)*(2*(2*n+1)*n.centralBinom)^2 := by
        have z : 0≤16*(n+1)*n.centralBinom^2 := Nat.zero_le _
        linarith only [z]
      _ = _ := by rw [←Nat.succ_mul_centralBinom_succ];ring

theorem raiz (p : 0<q) : 2^bits q≤2*q*(bits q).choose (q^2) := by
  have g := central (by positivity : 0<q^2)
  rw [Nat.centralBinom_eq_two_mul_choose] at g
  rw [bits,pow_mul,show (2:ℕ)^2=4 by rfl]
  by_contra! h
  have e := Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0)
  rw [mul_pow (2*q),mul_pow,show (2:ℕ)^2=4 by rfl] at e
  exact e.not_ge g

theorem bordes (p : 0<q) : q*2^bits q≤(bits q)*(bits q).choose (q^2) := by
  apply (Nat.mul_le_mul_left q (raiz p)).trans_eq
  rw [←mul_assoc,show q*(2*q)=bits q by unfold bits;ring]

theorem coste {A B : ℕ} (h : ∀ n<M+2^L, f n<L → Cita (f n) (x+A*n) (y+B*n))
    (b : #(aciertos L x A y B M L)+K≤2^L) :
    L*K≤∑ i ∈ range (2^L), f (M+i) := by
  let u := aciertos L x A y B M L
  let v := range (2^L) \ u
  have s : u⊆range (2^L) := fun _ e=>mem_range.mpr (mem.mp e).1
  have g : K≤#v := by
    unfold v
    rw [card_sdiff_of_subset s,card_range]
    unfold u;omega
  calc
    _ ≤ L*#v := Nat.mul_le_mul_left _ g
    _ = ∑ _ ∈ v, L := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ v, f (M+i) := by
      apply sum_le_sum
      intro i r
      obtain ⟨l,w⟩ := mem_sdiff.mp r
      have e := mem_range.mp l
      by_contra! t
      obtain ⟨j,p,k,z,b⟩ := h (M+i) (by omega) t
      exact w (mem.mpr ⟨e,j,by omega,k,by omega,b⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _=>Nat.zero_le _)

theorem bloque (p : Odd a) (s : Odd b) (v : forma d x a≠forma e y b) (r : 0<q)
    (l : umbral x y (bits q)≤M)
    (h : ∀ n<M+2^bits q, f n<bits q → Cita (f n) (x+2^d*a*n) (y+2^e*b*n)) :
    q*2^bits q≤∑ i ∈ range (2^bits q), f (M+i) :=
  (bordes r).trans (coste h (CodexBCitaEnBloque.bloque p s v l (by omega) _))

end CodexBMediaBinomial
#print axioms CodexBMediaBinomial.central
#print axioms CodexBMediaBinomial.raiz
#print axioms CodexBMediaBinomial.bordes
#print axioms CodexBMediaBinomial.coste
#print axioms CodexBMediaBinomial.bloque

