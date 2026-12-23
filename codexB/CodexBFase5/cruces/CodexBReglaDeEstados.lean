import CodexBAlcanzaCadaViajero

/- Codex B · Si una etiqueta predice su siguiente etiqueta y es
   constante en una subfamilia, es constante en toda la red.
   El conjunto de posibles etiquetas puede ser infinito. -/
namespace CodexBReglaDeEstados
open CodexBEncuentroDieciseis (viajero grande)
open CodexBUnaSalida (sigue enlaza)
open CodexBRedFuncional (mantiene)
open CodexBAlcanzaCadaViajero (universal clase)
open CodexBSumidero159 (fijo datos)
open IgualdadIdentitaria (Collatz Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {α : Type*} {f : ℕ → α} {x y w b h : ℕ}
set_option maxHeartbeats 1100000

def Determina (f : ℕ → α) : Prop :=
  ∀ a c, viajero a → viajero c → f a=f c → f (sigue a)=f (sigue c)

theorem itera (p : Determina f) (a : viajero x) (c : viajero y)
    (g : f x=f y) (m : ℕ) : f (sigue^[m] x)=f (sigue^[m] y) := by
  induction m with
  | zero => exact g
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact p _ _ (mantiene a m).1 (mantiene c m).1 ih

def Cubre (S : Set ℕ) : Prop := ∀ N w, viajero w →
    ∃ v∈S, viajero v ∧ ∃ m, N<m ∧ sigue^[m] v=w

theorem llega (a : viajero x) (b h : ℕ) : Cubre (clase x b h) := by
  intro N w p
  obtain ⟨_,g⟩ := universal a b h 0 N
  obtain ⟨v,t,_,q,m,l,_,e⟩ := g w p
  exact ⟨v,t,q,m,l,e⟩

theorem colapso {S : Set ℕ} (s : Cubre S) (p : Determina f)
    (h : ∀ u∈S, ∀ v∈S, f u=f v) (a : viajero w) : f w=f 159 := by
  obtain ⟨u,r,q,j,_,g⟩ := s 0 159 datos.1
  obtain ⟨v,t,d,k,l,e⟩ := s j w a
  have C := itera p d q (h _ t _ r) k
  rw [e] at C
  obtain ⟨i,b⟩ := Nat.exists_eq_add_of_le l.le
  rw [b,add_comm,Function.iterate_add_apply,g,fijo] at C
  exact C

theorem etiqueta (p : Determina f) (a : viajero x)
    (g : ∀ n, f (x+589824*(2^b*3^h*n))=f x) (q : viajero w) : f w=f 159 := by
  apply colapso (llega a b h) p _ q
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (g i).trans (g j).symm

theorem separa (p : Determina f) (a : viajero x) (q : viajero w) (e : f w≠f 159)
    (b h : ℕ) : ∃ n, f (x+589824*(2^b*3^h*n))≠f x := by
  by_contra! r
  exact e (etiqueta p a r q)

theorem una_clase {S : Set ℕ} (s : Cubre S) :
    Collatz ↔ ∀ v∈S, viajero v → ∃ n, sigue^[n] v=159 := by
  rw [CodexBSumidero159.collatz]
  constructor
  · exact fun a v _=>a v
  intro a w p
  obtain ⟨v,t,q,m,_,e⟩ := s 0 w p
  obtain ⟨n,g⟩ := a _ t q
  refine ⟨n,?_⟩
  rw [←e,←Function.iterate_add_apply,add_comm,Function.iterate_add_apply,g,fijo]

theorem decidir (p : viajero x) (b h : ℕ) :
    Collatz ↔ ∀ n, ∃ m, sigue^[m] (x+589824*(2^b*3^h*n))=159 := by
  rw [una_clase (llega p b h)]
  constructor
  · intro t n
    exact t _ ⟨n,rfl⟩ (by unfold viajero;rw [Nat.add_mul_mod_self_left];exact p)
  rintro u _ ⟨n,rfl⟩ _
  exact u n

end CodexBReglaDeEstados
#print axioms CodexBReglaDeEstados.itera
#print axioms CodexBReglaDeEstados.llega
#print axioms CodexBReglaDeEstados.colapso
#print axioms CodexBReglaDeEstados.etiqueta
#print axioms CodexBReglaDeEstados.separa
#print axioms CodexBReglaDeEstados.una_clase
#print axioms CodexBReglaDeEstados.decidir
