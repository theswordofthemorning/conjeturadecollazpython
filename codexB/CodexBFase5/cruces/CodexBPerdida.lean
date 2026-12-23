import CodexBImparEntreDos

/- Codex B · Un predicado que alterna demasiado en una progresión
   debe perderse al pasar de n a sus dos hijos. Se cuenta sólo la
   dirección verdadera a falsa. -/
namespace CodexBPerdida
open Filter Auditoria CodexBPliegue CodexBFronteraProgresion CodexBBalanceDoble
open scoped Classical
noncomputable section
variable {P Q : ℕ → Prop} {f : ℕ → ℝ} {r u i : ℕ}

def Sale (P : ℕ → Prop) (n : ℕ) := P n ∧ (¬P (2*n) ∨ ¬P (2*n+1))
def Entra (P : ℕ → Prop) (n : ℕ) := ¬P n ∧ (P (2*n) ∨ P (2*n+1))

theorem gana (h : Raro (Sale P)) : Raro (Entra P) := by
  rw [forma]
  refine compensa (p:=punto P) (valor _) ?_ ?_ (valor _)
    (fun n=>mul_nonneg (by norm_num) (valor _ n)) h.doble
  · intro n;unfold punto;split <;> norm_num
  intro n
  by_cases a : P n <;> by_cases b : P (2*n) <;> by_cases c : P (2*n+1) <;>
    norm_num [punto,Sale,Entra,a,b,c]

theorem hereda (h : Raro (Sale P)) : Arbol (punto P) := by
  apply Casi.reunir (m:=2) (by decide)
  intro r l
  have t := forma.mp (h.union (gana h))
  unfold Casi
  apply Summable.of_nonneg_of_le (fun _=>by positivity) _ t
  intro n
  dsimp only
  rw [show (2*n+r)/2=n by omega]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;>
    by_cases a : P n <;> by_cases b : P (2*n) <;> by_cases c : P (2*n+1) <;>
      norm_num [punto,Sale,Entra,a,b,c]

theorem cambio (h : Arbol f) : Cambios f := by
  refine pliega (q:=fun n=>n/2) h (by intro n;omega) ?_
  filter_upwards [eventually_ge_atTop 2] with n v
  omega

theorem muestra (h : Raro (Sale P)) (a : 0<u) (r : ℕ) :
    Cambios (fun n=>punto P (u*n+r)) := by
  have q := corre (cambio (hereda h)) a r (u+r)
  simpa only [Cambios,mul_add,mul_one,add_assoc] using q

theorem complemento (h : Cambios (fun n=>1-f n)) : Cambios f := by
  unfold Cambios Casi at *
  apply Summable.congr h
  intro n
  rw [show 1-f n-(1-f (n+1))= -(f n-f (n+1)) by ring,abs_neg]

theorem pierde (a : 0<u) (h : ¬Cambios (fun n=>f (u*n+r)))
    (v : (∀ n, punto P (u*n+r)=f (u*n+r)) ∨ (∀ n, punto P (u*n+r)=1-f (u*n+r))) :
    ¬Raro (Sale P) := by
  intro t
  have g := muestra t a r
  rcases v with w|w
  · simp only [w] at g
    exact h g
  · simp only [w] at g
    exact h (complemento (f:=fun n=>f (u*n+r)) g)

theorem desplaza (h : Raro P) (i : ℕ) : Raro (fun n=>P (n+i)) := by
  simpa only [one_mul] using h.restringe (by decide : 0<1) i

theorem retrocede (h : Raro (fun n=>P (n+i))) : Raro P := by
  rw [equivalencia] at h ⊢
  induction i with
  | zero => simpa only [add_zero] using h
  | succ i ih =>
    apply ih
    apply antes
    unfold punto at h
    simpa only [punto,show ∀ n:ℕ, n+1+i=n+(i+1) by intro n;omega] using h

theorem ventana (h : Raro P) (L : ℕ) : Raro (fun n=>∃ j≤L, P (n+j)) := by
  induction L with
  | zero => simpa using h
  | succ L ih =>
    apply (ih.union (desplaza h (L+1))).menor
    rintro n ⟨j,t,g⟩
    rcases lt_or_eq_of_le t with a|rfl
    · exact Or.inl ⟨j,by omega,g⟩
    · exact Or.inr g

theorem proximidad (h : Raro P) (L : ℕ)
    (w : ∀ n, L≤n → Q n → ∃ t, t≤n+L ∧ n≤t+L ∧ P t) : Raro Q := by
  apply retrocede (i:=L)
  apply (ventana h (2*L)).menor
  intro n g
  obtain ⟨t,u,v,l⟩ := w (n+L) (by omega) g
  exact ⟨t-n,by omega,by rwa [Nat.add_sub_of_le (by omega : n≤t)]⟩

end
end CodexBPerdida
#print axioms CodexBPerdida.gana
#print axioms CodexBPerdida.hereda
#print axioms CodexBPerdida.pierde
#print axioms CodexBPerdida.proximidad
