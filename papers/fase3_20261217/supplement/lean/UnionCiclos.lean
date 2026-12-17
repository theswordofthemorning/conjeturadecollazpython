/- Una colección finita de órbitas periódicas se enumera por sus
   puntos sin repetir. Se exige que T sea sobreyectiva en ella. -/
import ProductoInyectivo
namespace UnionCiclos
open Salidas TiempoTecho ProductoOrbita
variable {n N : Nat} {f v : Nat → Nat}

structure Ciclos (f v : Nat → Nat) (n N : Nat) : Prop where
  positivos : ∀ i, i<n → 0<f i
  menores : ∀ i, i<n → f i<N
  distintos : ∀ i j, i<j → j<n → f i≠f j
  sigue : ∀ i, i<n → ∃ j, j<n ∧ T (f i)=f j
  indice : ∀ i, i<n → v i<n
  previo : ∀ i, i<n → T (f (v i))=f i

theorem inyectiva (p : Ciclos f v n N) (i j : Nat) (d : i<j) (b : j<n) : v i≠v j := by
  intro e
  have t := p.previo i (by omega)
  rw [e,p.previo j b] at t
  exact p.distintos i j d b t.symm

theorem permutar (p : Ciclos f v n N) :
    prod f n ≤ prod (fun i => T (f i)) n := by
  have a (i : Nat) (t : i<n) : 0<T (f i) := TerminalesHuella.positivo (p.positivos i t) 1
  have w := ProductoInyectivo.comparar (f:=fun i => T (f i)) a p.indice (inyectiva p)
  have b : prod (fun i => T (f (v i))) n=prod f n := iguales p.previo
  rwa [b] at w

def impares (f : Nat → Nat) (n : Nat) := suma (fun i => f i%2) n

theorem porPunto (f : Nat → Nat) (n : Nat) :
    2^n*prod (fun i => T (f i)) n≤
      3^(impares f n)*prod (fun i => f i+1) n := by
  unfold impares
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have b : 2*T (f n)≤3^(f n%2)*(f n+1) := by
      by_cases h : f n%2=0
      · rw [h]; unfold T; split <;> omega
      rw [show f n%2=1 by omega]; unfold T; split <;> omega
    rw [prod,prod,suma,Nat.pow_succ,Nat.pow_add 3]
    calc
      _ = 2^n*prod (fun i => T (f i)) n*(2*T (f n)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul ih b
      _ = _ := by ac_rfl

theorem razon (p : Ciclos f v n N) (g : 0<N) : 2^n≤3^(impares f n)*N := by
  have a := telescopio p.positivos p.distintos g p.menores
  apply Nat.le_of_mul_le_mul_right _ (ProductoInyectivo.positivo p.positivos)
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (permutar p)
    _ ≤ _ := porPunto f n
    _ ≤ _ := Nat.mul_le_mul_left _ a
    _ = _ := by ac_rfl

theorem conserva (p : Ciclos f v n N) (g : Nat → Nat) :
    suma (fun i => g (f i)) n≤suma (fun i => g (T (f i))) n := by
  have b := SumaParidades.inyectiva (fun i => g (T (f i))) p.indice (inyectiva p)
  exact Nat.le_trans (SumaParidades.comparar (fun i t =>
    Nat.le_of_eq (congrArg g (p.previo i t).symm))) b

theorem vueltas (p : Ciclos f v n N) (h : Nat) :
    h*impares f n≤suma (fun i => PalabrasExcursion.cuenta h (f i)) n := by
  induction h with
  | zero => simp [PalabrasExcursion.cuenta,SumaParidades.constante]
  | succ h ih =>
    simp only [PalabrasExcursion.cuenta]
    rw [SumaParidades.adicion,Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.le_trans ih (conserva p (PalabrasExcursion.cuenta h))) _

theorem interior (p : Ciclos f v n N) (j i : Nat) (b : i<n) : iterar j (f i)<N := by
  induction j generalizing i with
  | zero => exact p.menores _ b
  | succ j ih =>
    obtain ⟨k,t,r⟩ := p.sigue i b
    rw [iterar,r]
    exact ih k t

end UnionCiclos
#print axioms UnionCiclos.razon
#print axioms UnionCiclos.vueltas
#print axioms UnionCiclos.interior
