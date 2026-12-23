import CodexBPosicion

/- Codex B · Una copia ordenada de todos los destinos admisibles.
   Se determina por una tabla finita y en cada fila se incluyen todos
   los restos, antes de preguntar por la clase de reunión. -/
namespace CodexBCopiaOrdenada
open Salidas Reinicios CodexBTrazo CodexBFilasEnteras CodexBPosicion
open CodexBTamanoSocio CodexBIdentidad IgualdadIdentitaria
variable {x y z d D w p i j r s M L t B : ℕ} {a : ℕ → ℕ}

def periodo (M w : ℕ) := 3^w*M
def Regla (M D w : ℕ) (a : ℕ → ℕ) :=
  ∀ y k, a (y+periodo M w*k)=a y+2^D*k

def Dirige (M L B D w p : ℕ) (a : ℕ → ℕ) :=
  Regla M D w a ∧ ∀ y, y%3≠0 → B<a y ∧ ∀ i≤L, ∀ r<M,
      Sitio D w p (r+M*(a y+i)) y

theorem escala (g : Filas M L t d w (2^(w+p)*y)) (u : 2*w+p<d)
    (v : 0<y) (k : ℕ) (l : i≤L) (b : r<M) :
    Sitio (d+(w+p)) w p (r+M*(t+2^(d+(w+p))*k+i)) (y+periodo M w*k) := by
  apply alinea _ u (by omega)
  obtain ⟨e,h⟩ := g i l r b
  have q := alzar d (r+M*(t+i)) (2^(w+p)*M*k)
  rw [e,h] at q
  rw [show r+M*(t+2^(d+(w+p))*k+i)=r+M*(t+i)+2^d*(2^(w+p)*M*k) by rw [pow_add];ring,
    show 2^(w+p)*(y+periodo M w*k)=2^(w+p)*y+3^w*(2^(w+p)*M*k) by unfold periodo;ring]
  exact q

theorem tabla (v : 0<M) (h : 0<w) (u : 2*w+p<d)
    (e : ∀ y, y%3≠0 → ∃ t>B, Filas M L t d w (2^(w+p)*y)) :
    ∃ a, Dirige M L B (d+(w+p)) w p a := by
  have aux (y : ℕ) : ∃ t, y%3≠0 → B<t ∧ Filas M L t d w (2^(w+p)*y) := by
    by_cases g : y%3≠0
    · obtain ⟨t,b,f⟩ := e y g
      exact ⟨t,fun _=>⟨b,f⟩⟩
    · exact ⟨0,fun q=>(g q).elim⟩
  choose t ht using aux
  let P := periodo M w
  have hp : 0<P := by unfold P periodo;positivity
  have dv : 3∣P := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : w≠0)) M
  let a := fun y=>t (y%P)+2^(d+(w+p))*(y/P)
  refine ⟨a,?_,?_⟩
  · intro y k
    change t ((y+P*k)%P)+2^(d+(w+p))*((y+P*k)/P) =
      (t (y%P)+2^(d+(w+p))*(y/P))+2^(d+(w+p))*k
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp]
    ring
  · intro y l
    have b : (y%P)%3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd y dv]
    obtain ⟨m,f⟩ := ht (y%P) b
    refine ⟨lt_of_lt_of_le m (Nat.le_add_right _ _),?_⟩
    intro i l r k
    have q := escala f u (show 0<y%P by omega) (y/P) l k
    rw [show y%P+periodo M w*(y/P)=y from Nat.mod_add_div y P] at q
    exact q

theorem construye (v : 0<M) (L : ℕ) :
    ∃ W, 0<W ∧ ∀ w≥W, ∀ B p, ∃ H, ∀ D≥H, ∃ a, Dirige M L B D w p a := by
  obtain ⟨W,g⟩ := todas v L
  refine ⟨W+1,by omega,fun w h B p=>?_⟩
  obtain ⟨A,f⟩ := g w (by omega)
  refine ⟨A+2*w+p+M*B+1+(w+p),fun D l=>?_⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show w+p≤D by omega)
  rw [add_comm] at hd
  subst D
  refine tabla v (by omega) (by omega) ?_
  intro y z
  have q : (2^(w+p)*y)%3≠0 := by
    intro a
    have s := (Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero a))
    exact s.elim (fun t=>by have := Nat.prime_three.dvd_of_dvd_pow t;omega)
      (fun t=>z (Nat.mod_eq_zero_of_dvd t))
  have k : 0<y := by omega
  have := Nat.lt_two_pow_self (n:=d-2*w)
  exact f d (by omega) _ q B (lt_of_lt_of_le (by omega)
    (Nat.le_mul_of_pos_right _ (by positivity)))

theorem separados (g : Dirige M L B D w p a)
    (q : y%3≠0) (v : z%3≠0) (b : y<z) (u : 0<M) : a y+L<a z := by
  have e := orden ((g.2 _ q).2 L le_rfl 0 u)
    ((g.2 _ v).2 0 (Nat.zero_le _) 0 u) b
  simp only [zero_add,add_zero] at e
  exact Nat.lt_of_mul_lt_mul_left e

theorem identidad (g : Dirige M L B D w p a) (q : y%3≠0) (l : i≤L) (b : r<M) :
    Identicos (r+M*(a y+i)) y := by
  exact ⟨D+w,0,(limites ((g.2 _ q).2 i l r b).1.1).2.2⟩

end CodexBCopiaOrdenada
#print axioms CodexBCopiaOrdenada.escala
#print axioms CodexBCopiaOrdenada.tabla
#print axioms CodexBCopiaOrdenada.construye
#print axioms CodexBCopiaOrdenada.separados
#print axioms CodexBCopiaOrdenada.identidad
