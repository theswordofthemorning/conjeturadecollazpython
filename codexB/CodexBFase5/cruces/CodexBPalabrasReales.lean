import CodexBPalabrasDeRed

/- Codex B · En ambos sentidos, contar un texto equivale a contar
   un recorrido que se realiza en el árbol. La prueba no necesita
   una cota para la cantidad de pasos. -/
namespace CodexBPalabrasReales
open CodexBArranque CodexBTextoDeUves CodexBLecturaUnica
open CodexBAbanicoDePiezas CodexBPalabrasDeRed CodexBAjusteEnlace
open CodexBNudoCorto CodexBFilasDeLectura
open CodexBNudoDeV (En dentro)
open CodexBSubfamiliasDelCruce (Filas)
open Pieza
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
  cortas largas palabras
variable {r s n x y z : ℕ} {L K : List Pieza} {a : ℕ → Bool}

theorem existe (p : Padre r) (h : L∈palabras a n r) :
    plena L ∧ largo L=n ∧ ∃ s, Padre s ∧ a s=true ∧ Filas r s L := by
  induction n using Nat.strong_induction_on generalizing r L with
  | h n ih =>
    rcases desarma h with ⟨rfl,b,rfl⟩|
      ⟨m,t,K,rfl,u,v,rfl⟩|⟨m,t,K,rfl,u,v,rfl⟩
    · refine ⟨by simp [plena],rfl,r,p,b,0,by decide,0,by decide,?_⟩
      intro j;exact rfl
    · obtain ⟨q,g⟩ := (recibe p).mp u
      obtain ⟨f,i,s,p0,e,c⟩ := ih m (by omega) q v
      refine ⟨?_,by rw [largo,paso,i,add_comm],s,p0,e,?_⟩
      · intro d j
        rcases List.mem_cons.mp j with rfl|j
        · exact trivial
        exact f _ j
      rw [Filas,largo,paso,mul_add,mul_one,total,precio]
      exact compone (CodexBCorteCatorce.correcta p q g).enlace c
        (fun _ _ _ j k=>⟨_,j,k⟩)
    obtain ⟨q,g⟩ := segunda.mp u
    obtain ⟨f,i,s,p0,e,c⟩ := ih m (by omega) q v
    refine ⟨?_,by rw [largo,paso,i,add_comm],s,p0,e,?_⟩
    · intro d j
      rcases List.mem_cons.mp j with rfl|j
      · exact g
      exact f _ j
    rw [Filas,largo,paso,mul_add,total,precio]
    exact compone (sale p q) c (fun _ _ _ j k=>⟨_,j,k⟩)

theorem recobra (p : En r x) (g : plena L) (e : lee L x y) (f : a (y%589824)=true) :
    L∈palabras a (largo L) r := by
  induction L generalizing r x with
  | nil =>
    rw [lee] at e
    subst y
    rw [largo,CodexBPalabrasDeRed.cero,←p.2]
    exact ⟨f,rfl⟩
  | cons d L ih =>
    obtain ⟨z,u,v⟩ : ∃ z, enlace d x z ∧ lee L z y := e
    have j := g d (by simp)
    have k : plena L := fun t h=>g t (List.mem_cons_of_mem _ h)
    rw [largo,add_comm]
    cases d with
    | una t s =>
      rw [enlace] at u
      have l := u.1.2.symm.trans p.2
      subst t
      exact una_mas ((recibe p.1).mpr ⟨u.2.1.1,CodexBIntermedioNecesario.necesario u⟩)
        (ih u.2.1 k v)
    | dos t s =>
      rw [enlace] at u
      have l := u.1.2.symm.trans p.2
      subst t
      exact dos_mas (segunda.mpr ⟨u.2.1.1,j⟩) (ih u.2.1 k v)

theorem exactas (p : Padre r) : L∈palabras a n r ↔
    plena L ∧ largo L=n ∧ ∃ x y, En r x ∧ lee L x y ∧ a (y%589824)=true := by
  constructor
  · intro h
    obtain ⟨f,g,s,q,b,_,_,_,_,j⟩ := existe p h
    exact ⟨f,g,_,_,dentro p _,j 0,by rw [(dentro q _).2];exact b⟩
  rintro ⟨f,rfl,x,y,u,v,w⟩
  exact recobra u f v w

theorem no_repite_origen (p : Padre r) (h : L∈palabras a n r) (g : K∈palabras a n r)
    (u : lee L x y) (v : lee K x z) : L=K ∧ y=z := by
  obtain ⟨q,i,_⟩ := existe p h
  obtain ⟨b,j,_⟩ := existe p g
  exact igual q b (i.trans j.symm) u v

end CodexBPalabrasReales
#print axioms CodexBPalabrasReales.existe
#print axioms CodexBPalabrasReales.recobra
#print axioms CodexBPalabrasReales.exactas
#print axioms CodexBPalabrasReales.no_repite_origen
