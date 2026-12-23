import CodexBPalabrasDeUnSoloViaje

/- Codex B · R264. Se permite elegir el alfabeto para una
   sola cola. Si d marcas bastan para leer b cifras desde
   cualquier posición y b alcanza q^d, la cola es periódica
   a partir de algún punto. -/
namespace CodexBLecturaEnUnaSolaCola
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBAlfabetoOptimoPorBloque (Mismas)
open CodexBCuatroCifrasYElExtremo (Igual)
open CodexBInduccionEnCincoLetras (Periodo)
open CodexBPalabrasDeUnSoloViaje (Muchas repite acorta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {q d a b i j m n x : ℕ} {g : ℕ → Fin q}
set_option maxHeartbeats 1600000

def Lee (g : ℕ → Fin q) (x b a d : ℕ) :=
  ∀ i j, Mismas b g (U^[i] x) (U^[j] x) d →
    Igual (U^[a] (U^[i] x)) (U^[a] (U^[j] x)) b

def Hay (x b q d : ℕ) := ∃ (g : ℕ → Fin q) (m a : ℕ), Lee g (U^[m] x) b a d

theorem menos (h : Lee g x b a d) (u : q^d≤b) : ¬Muchas (U^[a] x) (q^d) := by
  rintro ⟨f,k⟩
  let v : Fin (q^d+1) → Fin d → Fin q := fun t l=>g (U^[b*l.val] (U^[f t] x))
  have r : Function.Injective v := by
    intro i j t
    apply k
    change Igual (U^[f i] (U^[a] x)) (U^[f j] (U^[a] x)) (q^d)
    have p : Mismas b g (U^[f i] x) (U^[f j] x) d :=
      fun l z=>congrFun t ⟨l,z⟩
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,add_comm (f i) a,
      add_comm (f j) a,Function.iterate_add_apply,Function.iterate_add_apply]
    exact acorta (h _ _ p) u
  have l := Fintype.card_le_of_injective v r
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at l
  omega

theorem quita (h : Periodo (U^[m] x) n) : Periodo x n := by
  obtain ⟨i,t,g,r,e⟩ := h
  exact ⟨i+m,t,g,r,by rw [Function.iterate_add_apply];exact e⟩

theorem periodo (p : Sitio x) (h : Hay x b q d) (u : q^d≤b) : Periodo x (q^d) := by
  obtain ⟨g,m,a,t⟩ := h
  exact quita (quita (repite (mantiene (mantiene p m) a) (menos t u)))

theorem cola (h : Lee g x b a d) (m : ℕ) : Lee g (U^[m] x) b a d := by
  intro i j t
  rw [←Function.iterate_add_apply U i m,←Function.iterate_add_apply U j m] at t ⊢
  exact h _ _ t

theorem marca {r y : ℕ} (l : 0<r) (v : r≤q) (a : U^[r] y=y) :
    ∃ e : ℕ → Fin q, ∀ i j, e (U^[i] y)=e (U^[j] y) → U^[i] y=U^[j] y := by
  classical
  let h (z : ℕ) := ∃ i<q, U^[i] y=z
  let e (z : ℕ) : Fin q :=
    if p : h z then ⟨p.choose,p.choose_spec.1⟩ else ⟨0,l.trans_le v⟩
  have f : Function.IsPeriodicPt U r y := a
  have t (i : ℕ) : U^[(e (U^[i] y)).val] y=U^[i] y := by
    have g : h (U^[i] y) := ⟨i%r,(Nat.mod_lt _ l).trans_le v,f.iterate_mod_apply i⟩
    simp only [e,dite_eq_left g]
    exact g.choose_spec.2
  exact ⟨e,fun i j u=>(t i).symm.trans (by rw [u,t])⟩

theorem basta (h : Periodo x q) (b a d : ℕ) (l : 0<d) :
    ∃ (g : ℕ → Fin q) (m : ℕ), Lee g (U^[m] x) b a d := by
  obtain ⟨m,r,c,v,t⟩ := h
  obtain ⟨e,u⟩ := marca c v t
  refine ⟨e,m,?_⟩
  intro i j g
  have f := g 0 l
  rw [mul_zero] at f
  have w := u i j f
  intro k _
  rw [w]

theorem suficiente (h : Periodo x q) (b : ℕ) (l : 0<d) : Hay x b q d := by
  obtain ⟨g,m,t⟩ := basta h b 0 d l
  exact ⟨g,m,0,t⟩

end CodexBLecturaEnUnaSolaCola
#print axioms CodexBLecturaEnUnaSolaCola.menos
#print axioms CodexBLecturaEnUnaSolaCola.quita
#print axioms CodexBLecturaEnUnaSolaCola.periodo
#print axioms CodexBLecturaEnUnaSolaCola.cola
#print axioms CodexBLecturaEnUnaSolaCola.marca
#print axioms CodexBLecturaEnUnaSolaCola.basta
#print axioms CodexBLecturaEnUnaSolaCola.suficiente

