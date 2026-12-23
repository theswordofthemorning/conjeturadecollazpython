import CodexBRayoPrecio

/- Codex B · Los periodos de las copias se leen exactamente
   en la regla de los centros. Un retorno de los centros tampoco
   puede acumular una dilatación al dar la vuelta. -/
namespace CodexBPeriodoPrecio
open Filter CodexBEntorno CodexBEntrada CodexBFila CodexBRecorrido CodexBLimiteL
open CodexBPredecesores CodexBFlechaAfin CodexBLeyVuelta
variable {x a b i j m : ℕ} {F : ℕ → ℕ}

def Exacto (x j : ℕ) := 0<j ∧ limite^[j] x=x ∧ ∀ i, 0 < i → i<j → limite^[i] x≠x

theorem repite (p : 0<a) (q : 0<b) (h : ∀ t, 0<t → F (x+a*t)=x+b*t)
    (m t : ℕ) (r : 0<t) : F^[m] (x+a^m*t)=x+b^m*t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc,h _ (by positivity),
      mul_left_comm b (a^m),ih _ (by positivity),pow_succ,mul_assoc]

theorem unidad (h : Afin F x x) (l : 0<m) (g : ∀ᶠ d in cerca, F^[m] (x+d)=x+d) :
    ∀ᶠ d in cerca, F (x+d)=x+d := by
  obtain ⟨a,b,p,q,_,t⟩ := h
  obtain ⟨k,s⟩ := entorno.mp g
  have v := repite p.pos q.pos t m (6^k) (by positivity)
  rw [s _ (Nat.mul_pos (Nat.pow_pos p.pos) (by positivity)) (dvd_mul_left _ _)] at v
  have w := (Nat.pow_left_inj l.ne').mp
    (Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_left_cancel v))
  rw [←w] at t
  exact multiples p t

theorem regreso (p : Admite x) (v : limite^[j] x=x) :
    ∀ᶠ d in cerca, L^[j] (x+d)=x+d := by
  have a := iterada x j
  rw [v] at a
  by_cases r : Repite x
  · obtain ⟨_,m,l,h⟩ := CodexBPeriodoLocal.exacto_local p r
    refine unidad a l (h.mono ?_)
    intro d t
    rw [←Function.iterate_mul,mul_comm,Function.iterate_mul]
    exact Function.iterate_fixed t.1.2.1 _
  exact a.vuelve r

theorem todos (p : Admite x) (j : ℕ) :
    ∀ᶠ d in cerca, L^[j] (x+d)=x+d ↔ limite^[j] x=x := by
  by_cases w : limite^[j] x=x
  · exact (regreso p w).mono (fun _ t=>iff_of_true t w)
  have v : ∀ᶠ d in cerca, L^[j] (x+d)≠x+d := by
    by_contra h
    exact w ((iterada x j).a_menudo h)
  exact v.mono (fun _ t=>iff_of_false t w)

theorem transfiere (p : Admite x) (h : Exacto x j) :
    ∀ᶠ d in cerca, Periodo (x+d) j := by
  refine ((regreso p h.2.1).and (finitos j (fun i _=>todos p i))).mono ?_
  rintro d ⟨w,r⟩
  exact ⟨h.1,w,fun i l m t=>h.2.2 i l m ((r i m).mp t)⟩

theorem existe (g : Regresa x) : ∃ j, Exacto x j := by
  have r : ∃ d, 0<d ∧ limite^[d] x=x := by
    obtain ⟨k,e⟩ := g
    exact ⟨_,by omega,e⟩
  exact ⟨Nat.find r,(Nat.find_spec r).1,(Nat.find_spec r).2,
    fun _ p l h=>Nat.find_min r l ⟨p,h⟩⟩

theorem constante (p : Admite x) (h : Regresa x) :
    ∃ j, Exacto x j ∧ ∀ᶠ d in cerca, ∀ n, L^[n] (x+d)=x+d ↔ limite^[n] x=x := by
  obtain ⟨j,e⟩ := existe h
  refine ⟨j,e,((regreso p e.2.1).and (finitos j (fun i _=>todos p i))).mono ?_⟩
  rintro d ⟨r,v⟩ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n j with t|t
    · exact v n t
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
    rw [add_comm,Function.iterate_add_apply,r,Function.iterate_add_apply,e.2.1]
    exact ih k (by have := e.1;omega)

end CodexBPeriodoPrecio

#print axioms CodexBPeriodoPrecio.unidad
#print axioms CodexBPeriodoPrecio.todos
#print axioms CodexBPeriodoPrecio.transfiere
#print axioms CodexBPeriodoPrecio.constante
