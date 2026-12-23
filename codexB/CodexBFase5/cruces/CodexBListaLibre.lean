import CodexBVTrasV

/- Codex B · En lugar de visitar los impares de una lista se
   visitan sus V. Cada par consecutivo se rige por la misma regla.
   Ahora sirven los 6800 padres en cualquier posición. -/
namespace CodexBListaLibre
open Salidas Reinicios IgualdadIdentitaria CodexBArranque CodexBNudoDeV CodexBVTrasV
open CodexBUltimoBrazo CodexBEnlaceDeV CodexBAjusteEnlace CodexBTramosAltos CodexBPrimeraV
open CodexBCincoDescartes (Descarta)
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {x y z r s f t : ℕ} {L J : List ℕ}

def B (s : ℕ) : List ℕ → ℕ
  | [] => bitsV s
  | t::L => bitsV t+B s L

def H : ℕ → List ℕ → ℕ
  | r,[] => tritosV r
  | r,t::L => tritosV r+H t L

def Tira (s : ℕ) : ℕ → List ℕ → ℕ → ℕ → Prop
  | r,[],x,y => Nudo r s x y
  | r,t::L,x,y => ∃ z, Nudo r t x z ∧ Tira s t L z y

theorem existe (p : Padre r) (q : Padre s) (h : ∀ t∈L, Padre t) :
    Enlace r s (B s L) (H r L) (Tira s r L) := by
  induction L generalizing r with
  | nil =>
    obtain ⟨u,a,v,b,e⟩ := sale p q
    exact ⟨u,by rw [B];exact a,v,by rw [H];exact b,fun n=>by rw [Tira,B,H];exact e n⟩
  | cons t l ih =>
    have a := h t (by simp)
    rw [B,H]
    apply compone (sale p a) (ih a (fun z w=>h z (by simp [w])))
    intro x i y u v
    rw [Tira]
    exact ⟨_,u,v⟩

theorem junta (p : Tira s r L x y) (q : Tira f s J y z) :
    Tira f r (L++s::J) x z := by
  induction L generalizing r x with
  | nil =>
    rw [Tira] at p
    rw [List.nil_append,Tira]
    exact ⟨y,p,q⟩
  | cons t l ih =>
    rw [Tira] at p
    obtain ⟨u,e,h⟩ := p
    rw [List.cons_append,Tira]
    exact ⟨u,e,ih h⟩

theorem parte (p : Tira f r (L++s::J) x z) :
    ∃ y, Tira s r L x y ∧ Tira f s J y z := by
  induction L generalizing r x with
  | nil => simpa only [List.nil_append,Tira] using p
  | cons t l ih =>
    rw [List.cons_append,Tira] at p
    obtain ⟨u,e,h⟩ := p
    obtain ⟨y,a,b⟩ := ih h
    exact ⟨y,by rw [Tira];exact ⟨u,e,a⟩,b⟩

theorem total (p : Tira s r L x y) : Fuerte (B s L+H r L) x y := by
  induction L generalizing r x with
  | nil =>
    rw [Tira] at p
    rw [B,H];exact fuerte p
  | cons t l ih =>
    rw [Tira] at p
    obtain ⟨z,a,b⟩ := p
    rw [B,H,show bitsV t+B s l+(tritosV r+H t l)=bitsV t+tritosV r+(B s l+H t l) by omega]
    exact dos (fuerte a) (ih b)

theorem entre_dos (p : Tira s r L x y) :
    Par (V y) x y (B s L+H r L) 0 ∧ Descarta y x ∧
    Alto x (V y) (B s L+H r L+1) ∧ Alto y (V y) 1 ∧
    camino (B s L+H r L) (V x)=V y := by
  have c := (total p).1
  obtain ⟨a,b,h⟩ := da c
  refine ⟨a,b,c.2.2.2.1,h,?_⟩
  have o : x%2=1 := by
    have e : En r x := by
      cases L with
      | nil => rw [Tira] at p;exact p.1
      | cons t l => rw [Tira] at p;obtain ⟨_,g,_⟩ := p;exact g.1
    have := cuatro e;omega
  have k := c.2.2.2.1.1
  rwa [add_comm,camino_suma,show camino 1 x=V x by
    rw [camino_mas_uno,camino,paso_impar o,V]] at k

theorem cualquier_lista (p : Padre r) (q : Padre s) (h : ∀ t∈L, Padre t) :
    Enlace r s (B s L) (H r L) (fun x y=>Tira s r L x y ∧
      Par (V y) x y (B s L+H r L) 0 ∧ Descarta y x ∧
      Alto x (V y) (B s L+H r L+1) ∧ Alto y (V y) 1 ∧
      camino (B s L+H r L) (V x)=V y) := by
  obtain ⟨a,b,u,v,e⟩ := existe p q h
  exact ⟨a,b,u,v,fun n=>⟨e n,entre_dos (e n)⟩⟩

end CodexBListaLibre
#print axioms CodexBListaLibre.existe
#print axioms CodexBListaLibre.junta
#print axioms CodexBListaLibre.parte
#print axioms CodexBListaLibre.total
#print axioms CodexBListaLibre.entre_dos
#print axioms CodexBListaLibre.cualquier_lista
