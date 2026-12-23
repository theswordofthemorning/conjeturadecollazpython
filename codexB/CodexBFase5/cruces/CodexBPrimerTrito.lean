import CodexBPadresCadena

/- Codex B · En la primera profundidad ternaria que puede abaratar
   el paso, abaratar el paso y reducir el origen son equivalentes. -/
namespace CodexBPrimerTrito
open Salidas Reinicios CodexBCotasCadena CodexBDatosCadena CodexBPrefijoCadena
open CodexBOptimoCadena CodexBPadresCadena CodexBCuotaCadena CodexBExcesoPar
open CodexBReduccionClasica CodexBMenorAfin CodexBTarjeta CodexBTrazo
open CodexBCadenaAguda
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y B d w c h q : ℕ}

def ancho (h : ℕ) := 589824*3^h
theorem escala (h : ℕ) : ancho h=2^16*3^(2+h) := by rw [ancho,pow_add];ring

theorem precio (b : 0<B) :
    Clasica y B x (ancho h) ↔
    ∃ d, iterar d y=iterar 16 x ∧ peso d y≤peso 16 x+2+h ∧
         B=2^d*3^(peso 16 x+2+h-peso d y) := by
  rw [escala,cambia b,inversa b,←add_assoc]

theorem escala_corta (l : 2≤c ∧ c≤5) (s : q<cuota c) :
    589824*3^q<2^(16+c+2+q) := by
  obtain ⟨a,b⟩ := l
  interval_cases c <;> norm_num [cuota] at s <;> interval_cases q <;> decide

theorem escala_exacta (l : 2≤c ∧ c≤5) :
    2^(16+c+delta c)<ancho (cuota c) ∧ ancho (cuota c)<2^(16+c+delta c+1) := by
  obtain ⟨a,b⟩ := l
  interval_cases c <;> decide

theorem restringe (l : 2≤c ∧ c≤5) (t : q≤h) (s : h≤cuota c)
    (b : 16+c+2+q≤d) (p : 2^d*3^(h-q)≤ancho h) :
    h=cuota c ∧ q=cuota c ∧ d=16+c+delta c := by
  have v : 2^d≤589824*3^q := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<3^(h-q))
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le t]
    exact p
  have f : cuota c≤q := by
    by_contra! g
    exact (escala_corta l g).not_ge ((Nat.pow_le_pow_right (by decide) b).trans v)
  have e : q=cuota c := by omega
  have z : 2^d<2^(16+c+delta c+1) := v.trans_lt (by rw [e];exact (escala_exacta l).2)
  have r := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp z
  unfold delta at r ⊢
  omega

theorem extrae (g : iterar d y=iterar 16 x) (p : peso d y=peso 16 x+2+q)
    (a : Regla x 16 c) (e : d=16+c+delta c) (h : q=cuota c) : Principal x 16 c y := by
  subst q
  have t := (fuerza (CodexBOptimoCadena.impar a) g p).2 (by unfold delta at e;omega)
  obtain ⟨u,f⟩ := (RamaImpar.racha _ _).mp t
  have w := Cimas.subida _ _ _ f
  refine ⟨iterar (cuota c) y,⟨?_,?_⟩,u,w,f⟩
  · rw [←sumar,add_comm (cuota c),show 16+c+2+cuota c=d by unfold delta at e;omega,g]
  have v := Cota.sumaPeso (cuota c) (16+c+2) y
  rw [add_comm (cuota c),show 16+c+2+cuota c=d by unfold delta at e;omega,
    CodexBPruebaUnica.peso_lleno ⟨u,f⟩] at v
  omega

theorem menor_paso (a : x%589824∈QuinceMenos.pendientes)
    (v : c=coste (x%589824) 16) (s : h≤cuota c)
    (b : 0<B) (g : Clasica y B x (ancho h)) (l : B≤ancho h) :
    (y=x ∧ B=ancho h) ∨ (h=cuota c ∧ Principal x 16 c y ∧ B=2^(16+c+delta c)) := by
  obtain ⟨d,t,p,rfl⟩ := (precio b).mp g
  by_cases k : peso d y≤peso 16 x+2
  · have f : peso 16 x+2+h-peso d y=peso 16 x+2-peso d y+h := by omega
    rw [f,pow_add,←mul_assoc,ancho] at l ⊢
    have m := Nat.le_of_mul_le_mul_right l (by positivity : 0<3^h)
    obtain ⟨r,e⟩ := CodexBPrecioDeTres.dos a t k m
    exact .inl ⟨r,congrArg (·*3^h) e⟩
  obtain ⟨q,e⟩ := Nat.exists_eq_add_of_le (show peso 16 x+2≤peso d y by omega)
  have f := regla a le_rfl v
  have z := (fuerza (CodexBOptimoCadena.impar f) t e).1
  rw [show peso 16 x+2+h-peso d y=h-q by omega] at l ⊢
  obtain ⟨u,w,r⟩ := restringe f.rango (by omega) s z l
  exact .inr ⟨u,extrae t e f r w,by rw [u,w,r,Nat.sub_self,pow_zero,mul_one]⟩

end CodexBPrimerTrito
#print axioms CodexBPrimerTrito.precio
#print axioms CodexBPrimerTrito.escala_corta
#print axioms CodexBPrimerTrito.escala_exacta
#print axioms CodexBPrimerTrito.restringe
#print axioms CodexBPrimerTrito.extrae
#print axioms CodexBPrimerTrito.menor_paso
