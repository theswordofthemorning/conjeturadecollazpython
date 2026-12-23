import CodexBFaseRaiz
import CodexBInterior

/- Codex B · Franjas con la misma fase de llegada al 1. En una
   progresión completa el reloj T es común de antemano. -/
namespace CodexBFranjaFase
open CodexBFaseRaiz CodexBSincronia CodexBCopiaOrdenada CodexBBalanceDoble
open CodexBPliegue CodexBFronteraProgresion IgualdadIdentitaria
open CodexBFronteraClase CodexBClaseComun Auditoria
open scoped Classical
noncomputable section
variable {x n R u r : ℕ} {P : ℕ → Prop}

def Franja (R n : ℕ) :=
  R<n ∧ ∃ v : ℝ, |v|=1 ∧ ∀ z, z≤n+R → n≤z+R → fase z=v

theorem centro (h : Franja R n) : Identicos n 1 := by
  obtain ⟨_,v,q,g⟩ := h
  have e : |fase n|=1 := (congrArg abs (g n (by omega) (by omega))).trans q
  apply CodexBSumaSincrona.unidos.mpr
  by_contra! b
  simp [fase,b.1,b.2] at e

theorem iguales (h : Franja R n) (l : x≤n+R) (m : n≤x+R) : fase x=fase n := by
  obtain ⟨_,v,_,g⟩ := h
  exact (g x l m).trans (g n (by omega) (by omega)).symm

theorem junta (h : Franja R n) (l : x≤n+R) (m : n≤x+R) : Coinciden n x :=
  origen (centro h) (iguales h l m).symm

theorem muestra (R : ℕ) :
    ∃ u r, 0<u ∧ R<r ∧ ∀ i, punto (Franja R) (u*i+r)=marca 1 (u*i+r) := by
  obtain ⟨w,b,h⟩ := construye (by decide : 0<1) (2*R)
  obtain ⟨H,g⟩ := h w le_rfl 0 0
  obtain ⟨a,v⟩ := g H le_rfl
  have o := (v.2 1 (by decide)).1
  refine ⟨2^H,a 1+R,by positivity,by omega,?_⟩
  intro i
  let z := 1+periodo 1 w*i
  have q : z%3≠0 := by
    have d : 3∣periodo 1 w*i :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : w≠0)) 1) i
    unfold z
    omega
  have e : a z=a 1+2^H*i := v.1 _ _
  have f (x : ℕ) (l : a z≤x) (k : x≤a z+2*R) : Salidas.iterar H x=z := by
    have t := ((v.2 z q).2 _ (show x-a z≤2*R by omega) 0 (by decide)).1.1.1
    rw [zero_add,one_mul,Nat.add_sub_of_le l] at t
    exact t
  let j := 2^H*i+(a 1+R)
  have d : Franja R j ↔ Clase 1 j := by
    refine ⟨centro,fun t=>⟨by unfold j;omega,fase j,unidad t,?_⟩⟩
    intro y l k
    unfold j at *
    exact reloj ⟨H,(f y (by omega) (by omega)).trans (f _ (by omega) (by omega)).symm⟩
  change punto (Franja R) j=marca 1 j
  simp only [punto,marca,d]

theorem todos (s : Cambios (punto (Franja R))) : ∀ x, 0<x → Identicos x 1 := by
  obtain ⟨u,r,k,_,v⟩ := muestra R
  intro x p
  by_contra e
  apply vecinos (by decide : 0<1) p (mt identicos_symm e) k r
  have t := corre s k r (u+r)
  simp only [show ∀ i, u*i+(u+r)=u*(i+1)+r by intro i;ring,v] at t
  exact t

theorem propaga (k : 0<u) (s : Cambios (punto P))
    (v : ∀ i, P (u*i+r)) : Casi (punto P) (fun _=>1) := by
  apply Casi.reunir k
  intro j _
  exact (corre s k j r).cadena (Casi.exacta fun i=>ite_eq_left (v i))

theorem imposible (p : 0<R) : ¬Cambios (punto (Franja R)) := by
  intro s
  have h := todos s
  obtain ⟨u,r,k,q,v⟩ := muestra R
  have l : ∀ i, Franja R (u*i+r) := by
    intro i
    have z := v i
    have d : Clase 1 (u*i+r) := h _ (by omega)
    by_contra b
    simp [punto,marca,b,d] at z
  have t := propaga k s l
  apply CodexBFaseRaiz.cambio h
  unfold Casi at t
  apply Summable.of_nonneg_of_le (fun _=>by positivity) _ (t.mul_left 2)
  intro i
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change |fase i-fase (i+1)|≤2*|punto (Franja R) i-1|
  by_cases a : Franja R i
  · rw [iguales a (show i+1 ≤ i+R by omega) (by omega),sub_self,abs_zero]
    positivity
  simp only [punto,ite_eq_right a,zero_sub,abs_neg,abs_one,mul_one]
  exact (abs_sub _ _).trans (by linarith only [CodexBFaseRaiz.limite i,CodexBFaseRaiz.limite (i+1)])

end
end CodexBFranjaFase
#print axioms CodexBFranjaFase.centro
#print axioms CodexBFranjaFase.junta
#print axioms CodexBFranjaFase.muestra
#print axioms CodexBFranjaFase.todos
#print axioms CodexBFranjaFase.imposible
