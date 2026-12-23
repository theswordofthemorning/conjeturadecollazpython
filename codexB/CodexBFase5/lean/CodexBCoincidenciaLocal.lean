import CodexBMismoNombre

/- Codex B · La operación de tomar el centro se estabiliza.
   Todo tramo finito de la segunda regla puede leerse en ambas
   reglas simultáneamente alrededor del origen. -/
namespace CodexBCoincidenciaLocal
open Filter CodexBEntorno CodexBCima CodexBRecorrido CodexBFila CodexBEntrada
open CodexBFlechaAfin CodexBLimiteL CodexBPredecesores CodexBPeriodoPrecio
variable {x y a b t : ℕ} {F : ℕ → ℕ}

theorem repite (h : Enlaza x y a b) (t : ℕ) : Enlaza (x+a*t) (y+b*t) a b := by
  obtain ⟨i,j,w⟩ := h
  exact ⟨i,j,fun k=>by rw [add_assoc,←mul_add,add_assoc,←mul_add];exact w (t+k)⟩

theorem estable (q : Suave a) (r : Suave b) (h : Enlaza x y a b)
    (g : ∀ t, 0<t → F (x+a*t)=y+b*t) (u : 0<t) :
    Afin F (x+a*t) (F (x+a*t)) := by
  rw [g _ u]
  refine ⟨a,b,q,r,repite h t,?_⟩
  intro k _
  rw [add_assoc,←mul_add,g _ (by omega),mul_add,add_assoc]

theorem coincide (x n : ℕ) :
    ∀ᶠ d in cerca, L^[n] (x+d)=limite^[n] (x+d) := by
  obtain ⟨a,b,q,r,h,g⟩ := iterada x n
  exact multiples q (fun t u=>(estable q r h g u).unico (iterada _ _))

theorem dos_reglas (x N : ℕ) :
    ∀ᶠ d in cerca, ∀ i≤N, L^[i] (x+d)=limite^[i] (x+d) :=
  (finitos (N+1) (fun i _=>coincide x i)).mono (fun _ w i l=>w i (by omega))

theorem toda (p : Admite x) (r : Regresa x) :
    ∀ᶠ d in cerca, ∀ i, L^[i] (x+d)=limite^[i] (x+d) := by
  obtain ⟨j,h⟩ := CodexBPeriodoPrecio.existe r
  refine ((dos_reglas x j).and (regreso p h.2.1)).mono ?_
  rintro d ⟨t,u⟩ i
  have v : limite^[j] (x+d)=x+d := (t j le_rfl).symm.trans u
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_or_ge i j with a|a
    · exact t i a.le
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [add_comm,Function.iterate_add_apply,u,Function.iterate_add_apply,v]
    exact ih k (by have := h.1;omega)

theorem idempotente (x : ℕ) : Afin limite x (limite x) := by
  obtain ⟨a,b,p,q,r,u⟩ := regular x
  refine ⟨a,b,p,q,r,?_⟩
  intro k l
  exact ((regular _).unico (estable p q r u l)).trans (u k l)

theorem aproxima (h : Afin F x y) (R S M : ℕ) :
    ∀ᶠ d in cerca, M<F (x+d) ∧ F (x+d)≡y [MOD 2^R*3^S] := by
  refine h.vecindad (P:=fun z=>M<z ∧ z≡y [MOD 2^R*3^S]) ?_
  refine ((alto M).and ((dos R).prod (tres S)).divide).mono ?_
  rintro d ⟨a,g⟩
  exact ⟨by omega,(Nat.modEq_iff_dvd' (Nat.le_add_right y d)).mpr
    (by rw [Nat.add_sub_cancel_left];exact g) |>.symm⟩

end CodexBCoincidenciaLocal

#print axioms CodexBCoincidenciaLocal.dos_reglas
#print axioms CodexBCoincidenciaLocal.toda
#print axioms CodexBCoincidenciaLocal.idempotente
#print axioms CodexBCoincidenciaLocal.aproxima
