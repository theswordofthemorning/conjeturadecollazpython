import CodexBCircuitoDeMinimos

/- Codex B · R194. Los enlaces del circuito se ven una y otra
   vez en la MISMA órbita. Se pueden intercalar otros enlaces
   entre dos de ellos. El enunciado final omite los mínimos. -/
namespace CodexBCircuitoQueInsiste
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo impares)
open CodexBPalabrasDeCincoLetras (Dibujo mantiene observa)
open CodexBCincoPorCuatro (indice cantidad finito)
open CodexBMinimosPorDibujo (Cerrado Simple pasa)
open CodexBCircuitoDeMinimos (suma Crece cotas)
open CodexBInduccionEnCincoLetras (dos)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w z x b n i j d N : ℕ} {f : ℕ → ℕ}
set_option maxHeartbeats 1650000

def Frecuente (w x n : ℕ) := ∀ N, ∃ i, N ≤ i ∧ Dibujo x (U^[i] w) n
def Cola (w N : ℕ) := {z | ∃ i, N ≤ i ∧ U^[i] w=z}

def Circuito (w b : ℕ) := ∃ f x d, 0<d ∧ d≤cantidad b ∧ f^[d] x=x ∧
  Simple b x d f ∧ Crece f x d ∧
  ∀ i, let y := f^[i] x
       Sitio y ∧ Dibujo (U y) (f y) b ∧ Frecuente w y (b+1)

theorem ultimo {α : Type} [Finite α] (g : ℕ → α) :
    ∃ N, ∀ i, N ≤ i → ∀ L, ∃ j, L≤j ∧ g i=g j := by
  classical
  have uno (a : α) : ∃ N, ∀ i, N ≤ i → g i=a → ∀ L, ∃ j, L≤j ∧ a=g j := by
    by_cases h : ∀ L, ∃ j, L≤j ∧ a=g j
    · exact ⟨0,fun _ _ _=>h⟩
    push Not at h
    obtain ⟨N,r⟩ := h
    exact ⟨N,fun i k e=>False.elim (r i k e.symm)⟩
  choose u t using uno
  obtain ⟨M,h⟩ := Finite.bddAbove_range u
  exact ⟨M,fun i k=>t (g i) i (le_trans (h (Set.mem_range_self (g i))) k) rfl⟩

theorem fija (p : Sitio w) (n : ℕ) :
    ∃ N, ∀ z∈Cola w N, Frecuente w z n := by
  obtain ⟨N,t⟩ := ultimo (fun i=>indice (U^[i] w) n)
  refine ⟨N,?_⟩
  rintro _ ⟨i,k,rfl⟩ L
  obtain ⟨j,l,e⟩ := t i k L
  exact ⟨j,l,(finito (mantiene p i) (mantiene p j)).mp e⟩

theorem cerrada (p : Sitio w) (N : ℕ) : Cerrado (Cola w N) := by
  constructor
  · rintro _ ⟨i,_,rfl⟩
    exact mantiene p i
  rintro _ ⟨i,g,rfl⟩
  exact ⟨i+1,by omega,Function.iterate_succ_apply' ..⟩

theorem aparece (p : Sitio w) (h : ¬Identicos w 1) (l : b≤4) : Circuito w b := by
  obtain ⟨N,t⟩ := fija p (b+1)
  have a : (Cola w N).Nonempty := ⟨_,N,le_rfl,rfl⟩
  have u : ∀ z∈Cola w N, ¬Identicos z 1 := by
    rintro _ ⟨i,_,rfl⟩ e
    exact h (identicos_trans (CodexBCincoPosiciones.mismo w i) e)
  have c := cerrada p N
  obtain ⟨x,d,m,r,k,v,s,g,_⟩ := CodexBCircuitoDeMinimos.circuito c a u l
  refine ⟨_,_,_,r,k,v,s,g,fun i=>?_⟩
  have q := (CodexBMinimosPorDibujo.mantiene c m i).1
  exact ⟨c.sitios q,(CodexBMinimosPorDibujo.paso c q b).2.1,t _ q⟩

theorem acaba (p : Sitio w) (h : Identicos w 1) : ∃ N, ∀ i, N ≤ i → U^[i] w=2 := by
  have g : Identicos 2 1 := (CodexBAlturasCerradas.igual_primero _).mpr ⟨1,by decide +kernel⟩
  obtain ⟨i,j,t⟩ := (CodexBMismoViajeEnCincoLetras.identidad p dos.1).mp
    (identicos_trans h (identicos_symm g))
  have a : Function.IsFixedPt U 2 := dos.2
  have e : U^[j] 2=2 := a.iterate j
  refine ⟨i,fun k u=>?_⟩
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [add_comm,Function.iterate_add_apply,t,e]
  exact a.iterate v

theorem excluye (p : Sitio w) (h : Circuito w b) : ¬Identicos w 1 := by
  obtain ⟨f,x,d,_,_,_,_,a,t⟩ := h
  intro e
  obtain ⟨N,u⟩ := acaba p e
  have k (i : ℕ) : largo (f^[i] x)=2 := by
    obtain ⟨q,_,g⟩ := t i
    obtain ⟨j,r,v⟩ := g N
    rw [u _ r] at v
    rw [largo,observa q dos.1 v];rfl
  have r : ∀ n, suma largo f x n=2*n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [suma,ih,k,Nat.mul_succ]
  unfold Crece at a
  rw [r,pow_mul] at a
  exact a.not_ge ((Nat.pow_le_pow_right (by decide) (cotas f x d).2).trans
    (Nat.pow_le_pow_left (by decide) _))

theorem exacto (p : Sitio w) (l : b≤4) : ¬Identicos w 1 ↔ Circuito w b :=
  ⟨fun h=>aparece p h l,excluye p⟩

end CodexBCircuitoQueInsiste
#print axioms CodexBCircuitoQueInsiste.ultimo
#print axioms CodexBCircuitoQueInsiste.aparece
#print axioms CodexBCircuitoQueInsiste.acaba
#print axioms CodexBCircuitoQueInsiste.excluye
#print axioms CodexBCircuitoQueInsiste.exacto
