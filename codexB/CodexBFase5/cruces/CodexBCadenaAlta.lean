import CodexBEnlaceDeV

/- Codex B · La lista puede ser vacía, arbitrariamente larga, con
   repeticiones y en cualquier orden. El padre del último viajero
   es libre incluso si es múltiplo de tres. -/
namespace CodexBCadenaAlta
open Salidas Reinicios IgualdadIdentitaria CodexBArranque CodexBPadresAltos
open CodexBPuenteAlto CodexBEnlaceDeV CodexBUltimoBrazo CodexBAjusteEnlace
open CodexBPrimeraV CodexBTramosAltos
open CodexBCincoDescartes (Descarta)
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {r s f x y i : ℕ} {L : List ℕ}

def B (s : ℕ) : List ℕ → ℕ
  | [] => bitsV s
  | t::l => bits t+B s l

def H : ℕ → List ℕ → ℕ
  | r,[] => tritosV r
  | r,t::l => tritos r+H t l

def Ruta (s : ℕ) : ℕ → List ℕ → ℕ → ℕ → Prop
  | r,[],x,y => Cierre (bitsV s+tritosV r) x y
  | r,t::l,x,y => ∃ u, Paso (bits t+tritos r) x (P t u) ∧ Ruta s t l (P t u) y

theorem existe (p : Padre r) (q : Padre s) (h : ∀ t∈L, t∈unidades) :
    Enlace r s (B s L) (H r L) (Ruta s r L) := by
  induction L generalizing r with
  | nil =>
    obtain ⟨u,a,v,b,e⟩ := CodexBEnlaceDeV.enlace p q
    exact ⟨u,by rw [B];exact a,v,by rw [H];exact b,fun n=>by rw [Ruta,B,H];exact e n⟩
  | cons t l ih =>
    have u := h t (by simp)
    rw [B,H]
    apply compone (CodexBPuenteAlto.enlace p u)
      (ih (filtro.mp u).1 (fun z w=>h z (by simp [w])))
    intro x i y a b
    rw [Ruta]
    exact ⟨i,a,b⟩

theorem entero (p : 0<x) (g : Ruta s r L x y) :
    Cierre (B s L+H r L) x y := by
  induction L generalizing r x with
  | nil => rw [Ruta] at g;rw [B,H];exact g
  | cons t l ih =>
    rw [Ruta] at g
    obtain ⟨u,e,f⟩ := g
    rw [B,H,show bits t+B s l+(tritos r+H t l)=bits t+tritos r+(B s l+H t l) by omega]
    exact alarga e (ih (p.trans e.1) f) p

theorem todo (p : Padre r) (q : Padre s) (h : ∀ t∈L, t∈unidades) :
    Enlace r s (B s L) (H r L) (fun x y=>Ruta s r L x y ∧
      Par (V y) x y (B s L+H r L) 0 ∧ Descarta y x ∧
      Alto x (V y) (B s L+H r L+1) ∧ Alto y (V y) 1) := by
  obtain ⟨u,a,v,b,e⟩ := existe p q h
  refine ⟨u,a,v,b,fun n=>?_⟩
  have c := entero (positivo p _) (e n)
  obtain ⟨t,l,w⟩ := da c
  exact ⟨e n,t,l,c.2.2.2.1,w⟩

end CodexBCadenaAlta
#print axioms CodexBCadenaAlta.existe
#print axioms CodexBCadenaAlta.entero
#print axioms CodexBCadenaAlta.todo
