import CodexBUmbralExacto
import CodexBVDeLaExcepcion

/- Codex B · Libertad para elegir qué fechas compara cada viajero.
   Basta que cada arista del mapa entre no múltiplos de tres quede
   respaldada por dos fechas consecutivas de un mismo viajero. -/
namespace CodexBRedConRelevos
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero continua)
open CodexBUmbralDeVentanas (despues)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] T iterar QuinceMenos.pendientes

abbrev Regla := ℕ → ℕ → Prop
def compara (L : Regla) (x y : ℕ) := viajero x ∧ viajero y ∧
  ∃ i j, L x i ∧ L y j ∧ iterar i x=iterar j y
def grupo (L : Regla) := Relation.EqvGen (compara L)
def participa (L : Regla) (x : ℕ) := viajero x ∧ ∃ i, 0< i ∧ L x i
def releva (L : Regla) := ∀ z, z%3≠0 →
  ∃ w, viajero w ∧ ∃ i, L w i ∧ L w (i+1) ∧ iterar i w=z
def lleva (L : Regla) (x z : ℕ) :=
  ∃ w, grupo L x w ∧ viajero w ∧ ∃ i, L w i ∧ iterar i w=z

variable {L M : Regla} {x y z i j : ℕ}

theorem dentro (u : ∀ w i, L w i → M w i) (g : grupo L x y) : grupo M x y := by
  induction g with
  | rel _ _ h =>
    obtain ⟨p,q,i,j,a,b,e⟩ := h
    exact .rel _ _ ⟨p,q,i,j,u _ _ a,u _ _ b,e⟩
  | refl => exact .refl _
  | symm _ _ _ a => exact .symm _ _ a
  | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

theorem misma (g : grupo L x y) : Identicos x y := by
  induction g with
  | rel _ _ a =>
    obtain ⟨_,_,i,j,_,_,e⟩ := a
    exact (CodexBIdentidad.shortcut _ _).mpr ⟨i,j,e⟩
  | refl => exact (CodexBIdentidad.shortcut _ _).mpr ⟨0,0,rfl⟩
  | symm _ _ _ h => exact identicos_symm h
  | trans _ _ _ _ _ a b => exact identicos_trans a b

theorem paso (u : releva L) (v : lleva L x z) (h : z%3≠0) : lleva L x (T z) := by
  obtain ⟨w,g,p,i,a,e⟩ := v
  obtain ⟨y,q,j,b,c,f⟩ := u z h
  have t : compara L w y := ⟨p,q,i,j,a,b,e.trans f.symm⟩
  exact ⟨y,.trans _ _ _ g (.rel _ _ t),q,j+1,c,by rw [sumar,f,iterar,iterar]⟩

theorem continua_desde (u : releva L) (p : viajero x) (l : 0< i) (a : L x i) (k : ℕ) :
    lleva L x (iterar (i+k) x) := by
  induction k with
  | zero => exact ⟨x,.refl _,p,i,a,rfl⟩
  | succ k ih =>
    rw [←Nat.add_assoc,sumar (i+k),iterar,iterar]
    exact paso u ih (despues p (by omega))

theorem coincide (a : lleva L x z) (b : lleva L y z) : grupo L x y := by
  obtain ⟨w,g,p,i,a,e⟩ := a
  obtain ⟨v,h,q,j,b,f⟩ := b
  have t : compara L w v := ⟨p,q,i,j,a,b,e.trans f.symm⟩
  exact .trans _ _ _ g (.trans _ _ _ (.rel _ _ t) (.symm _ _ h))

theorem completa (u : releva L) (p : participa L x) (q : participa L y) :
    grupo L x y ↔ Identicos x y := by
  refine ⟨misma,?_⟩
  intro e
  obtain ⟨i,j,f⟩ := (CodexBIdentidad.shortcut _ _).mp e
  obtain ⟨h,k,l,a⟩ := p
  obtain ⟨v,r,t,b⟩ := q
  have c := continua_desde u h l a (i+r)
  have d := continua_desde u v t b (j+k)
  rw [show k+(i+r)=i+(k+r) by omega,continua f] at c
  rw [show r+(j+k)=j+(k+r) by omega] at d
  exact coincide c d

theorem acota {D : ℕ} (h : ∀ w i, L w i → i≤D)
    (g : grupo L x y) : CodexBRedDePlazo.grupo D x y := by
  induction g with
  | rel _ _ a =>
    obtain ⟨p,q,i,j,a,b,e⟩ := a
    exact .rel _ _ ⟨p,q,i,h _ _ a,j,h _ _ b,e⟩
  | refl => exact .refl _
  | symm _ _ _ a => exact .symm _ _ a
  | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

end CodexBRedConRelevos
#print axioms CodexBRedConRelevos.completa
#print axioms CodexBRedConRelevos.acota
