import CodexBTreintaYSietePorBit

/- Codex B · R289. Lo leído en cada capa es exacto, y la
   reunión visible es creciente. Para una colección finita
   la relación completa se alcanza simultáneamente. -/
namespace CodexBTriangulacionDeTodasLasRamas
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBCuatroCifrasYElExtremo (Igual)
open CodexBTreintaYSietePorBit (triangula)
open CodexBMismoViajeEnCincoLetras (identidad)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z k h w n : ℕ}
set_option maxHeartbeats 1500000

def Ve (x y k : ℕ) :=
  ∃ i j, i≤k ∧ j≤k ∧ Igual (U^[i] x) (U^[j] y) k

def Alcanza (x y k : ℕ) :=
  ∃ i j, i≤k ∧ j≤k ∧ U^[i] x=U^[j] y

theorem exacta (p : Sitio x) (q : Sitio y) (a : x<2^w) (b : y<2^w)
    (t : 37*w≤k) : Ve x y k ↔ Alcanza x y k := by
  exact ⟨fun ⟨i,j,l,r,v⟩=>⟨i,j,l,r,(triangula p q a b t l r).mp v⟩,
    fun ⟨i,j,l,r,v⟩=>⟨i,j,l,r,(triangula p q a b t l r).mpr v⟩⟩

theorem clase (p : Sitio x) (q : Sitio y) (a : x<2^w) (b : y<2^w)
    (t : 37*w≤k) (g : Ve x y k) : Identicos x y := by
  obtain ⟨i,j,_,_,v⟩ := (exacta p q a b t).mp g
  exact (identidad p q).mpr ⟨i,j,v⟩

theorem crece (p : Sitio x) (q : Sitio y) (a : x<2^w) (b : y<2^w)
    (t : 37*w≤k) (g : Ve x y k) (u : k≤n) : Ve x y n := by
  obtain ⟨i,j,l,r,v⟩ := (exacta p q a b t).mp g
  exact (exacta p q a b (t.trans u)).mpr ⟨i,j,l.trans u,r.trans u,v⟩

theorem encadena (a : Alcanza x y k) (b : Alcanza y z h) : Alcanza x z (k+h) := by
  obtain ⟨i,j,l,r,v⟩ := a
  obtain ⟨s,m,c,d,e⟩ := b
  exact ⟨s+i,j+m,by omega,by omega,by
    rw [Function.iterate_add_apply,v,←Function.iterate_add_apply,
      add_comm s j,Function.iterate_add_apply,e,←Function.iterate_add_apply]⟩

theorem triangulo (p : Sitio x) (q : Sitio y) (r : Sitio z)
    (a : x<2^w) (b : y<2^w) (c : z<2^w)
    (t : 37*w≤k) (s : 37*w≤h) (g : Ve x y k) (f : Ve y z h) : Ve x z (k+h) :=
  (exacta p r a c (by omega)).mpr (encadena
    ((exacta p q a b t).mp g) ((exacta q r b c s).mp f))

theorem aparece (p : Sitio x) (q : Sitio y) (g : Identicos x y) :
    ∃ n, ∀ k≥n, Ve x y k := by
  obtain ⟨i,j,t⟩ := (identidad p q).mp g
  exact ⟨max i j,fun k u=>⟨i,j,by omega,by omega,by rw [t];exact fun _ _=>rfl⟩⟩

theorem eventual (p : Sitio x) (q : Sitio y) (a : x<2^w) (b : y<2^w) :
    Identicos x y ↔ ∃ k, 37*w≤k ∧ Ve x y k := by
  constructor
  · intro g
    obtain ⟨n,f⟩ := aparece p q g
    exact ⟨max n (37*w),le_max_right ..,f _ (le_max_left ..)⟩
  exact fun ⟨_,t,g⟩=>clase p q a b t g

theorem uniforme {P : ℕ → ℕ → Prop} (n : ℕ)
    (u : ∀ i<n, ∃ s, ∀ k≥s, P i k) : ∃ s, ∀ k≥s, ∀ i<n, P i k := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ _=>by omega⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i l=>u i (by omega))
    obtain ⟨c,d⟩ := u n (by omega)
    refine ⟨max a c,?_⟩
    intro k t i l
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with z|rfl
    · exact b k (by omega) i z
    exact d k (by omega)

theorem mapa (w : ℕ) : ∃ n, 37*w≤n ∧ ∀ k≥n, ∀ x<2^w, ∀ y<2^w,
    Sitio x → Sitio y → (Ve x y k ↔ Identicos x y) := by
  have g : ∃ n, ∀ k≥n, ∀ x<2^w, ∀ y<2^w, Sitio x → Sitio y → Identicos x y → Ve x y k := by
    apply uniforme
    intro x a
    apply uniforme
    intro y b
    by_cases h : Sitio x ∧ Sitio y ∧ Identicos x y
    · obtain ⟨n,f⟩ := aparece h.1 h.2.1 h.2.2
      exact ⟨n,fun _ t _ _ _=>f _ t⟩
    exact ⟨0,fun _ _ p q e=>False.elim (h ⟨p,q,e⟩)⟩
  obtain ⟨n,f⟩ := g
  exact ⟨max n (37*w),le_max_right ..,fun k t x a y b p q=>
    ⟨clase p q a b (by omega),f k (by omega) x a y b p q⟩⟩

end CodexBTriangulacionDeTodasLasRamas
#print axioms CodexBTriangulacionDeTodasLasRamas.exacta
#print axioms CodexBTriangulacionDeTodasLasRamas.clase
#print axioms CodexBTriangulacionDeTodasLasRamas.crece
#print axioms CodexBTriangulacionDeTodasLasRamas.triangulo
#print axioms CodexBTriangulacionDeTodasLasRamas.eventual
#print axioms CodexBTriangulacionDeTodasLasRamas.mapa

