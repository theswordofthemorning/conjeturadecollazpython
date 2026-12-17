/- Una fecha nueva en el conjunto de terminales fuerza una clase
   binaria de la entrada. La clase 3 módulo 16 permite reiterar. -/
import TerminalesHuella
import OchoHuella
namespace FechasTerminales
open Salidas RaicesGrafo HuellaPrefijo VecinasPrefijo TerminalesHuella InversaHuellas

def Nueva (a : Nat) := ∃ s, Hoja (T a) s ∧ ¬Hoja a s

theorem paso {a b s : Nat} (h : Baja a b) (q : Hoja b s) : Hoja a s :=
  ⟨unir (uno h) q.1,q.2⟩

theorem abrir {a b s : Nat} (h : Baja a b) (q : Hoja a s) :
    ∃ c, Baja a c ∧ Hoja c s := by
  obtain ⟨⟨n,w⟩,t⟩ := q
  cases w with
  | fin => exact False.elim (t _ h)
  | paso r p => exact ⟨_,r,⟨_,p⟩,t⟩

theorem par {a : Nat} (_p : 0<a) (q : a%2=0) : ¬Nueva a := by
  rintro ⟨s,v,l⟩
  apply l
  rw [show T a=a/2 by unfold T; split <;> omega] at v
  exact paso (Or.inl ⟨q,rfl⟩) v

theorem impar {a : Nat} (p : a%2=1) : Baja (T a) a := by
  refine Or.inr (Or.inr (Or.inl ?_))
  unfold T
  split <;> omega

theorem unoCuatro {a : Nat} (p : a%4=1) : ¬Nueva a := by
  rintro ⟨s,v,l⟩
  have h : 3*a+1=2*T a := by unfold T; split <;> omega
  obtain ⟨b,u,w⟩ := abrir (impar (by omega : a%2=1)) v
  rcases (show b=a ∨ (a>1 ∧ 4*b=3*a+1) by unfold Baja at u; omega) with rfl|q
  · exact l w
  exact l (paso (Or.inr (Or.inl ⟨q.1,p,q.2⟩)) w)

theorem siete {a : Nat} (p : a%8=7) (g : Nueva a) : a%32=23 := by
  obtain ⟨s,v,l⟩ := g
  have h : 3*a+1=2*T a := by unfold T; split <;> omega
  obtain ⟨b,u,w⟩ := abrir (impar (by omega : a%2=1)) v
  have e : b≠a := by rintro rfl; exact l w
  have y : T a=2*b+1 ∧ ∃ F, FinImpar b F ∧ F%4=3 := by
    have := (inversa (menor (by omega) u).1).mp u
    unfold Sube at this
    unfold Baja at u
    rcases this with r|r|r|r
    all_goals first | omega | exact r
  obtain ⟨z,F,f,k⟩ := y
  rw [z] at h
  obtain ⟨r,q⟩ := mixto h f k
  have d := OchoHuella.filtro f k
  by_cases t : b%4=1
  · omega
  obtain ⟨c,i,j⟩ := abrir q w
  have m : c=a/2 := by
    rcases i with i|i|i|⟨_,_,_,G,x,o⟩
    · omega
    · omega
    · omega
    have := unico f x
    omega
  exact False.elim (l (paso r (by rwa [← m])))

theorem deTres (k : Nat) : Baja (16*k+3) (8*k+1) := by
  refine Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,9*(4*k+1),?_,?_⟩))
  · exact ⟨2,4*k+1,by omega,by omega,rfl⟩
  omega

theorem dobleD {a b s : Nat} (p : a%4=1) (v : 4*b=3*a+1) (q : Hoja b s) : Hoja a s := by
  by_cases h : a=1
  · rwa [show a=b by omega]
  exact paso (Or.inr (Or.inl ⟨by omega,p,v⟩)) q

theorem tercera (k : Nat) {s : Nat} :
    Hoja (T (16*k+3)) s ↔ Hoja (16*k+3) s ∨ Hoja (T (6*k+1)) s := by
  have e : T (16*k+3)=24*k+5 := by unfold T; split <;> omega
  have y : T (6*k+1)=9*k+2 := by unfold T; split <;> omega
  have i := impar (by omega : (16*k+3)%2=1)
  rw [e] at i
  rw [e,y]
  have d : Baja (24*k+5) (18*k+4) := Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  have z : Baja (18*k+4) (9*k+2) := Or.inl ⟨by omega,by omega⟩
  constructor
  · intro h
    obtain ⟨a,r,t⟩ := abrir i h
    rcases (show a=16*k+3 ∨ a=18*k+4 ∨ a=12*k+2 by unfold Baja at r; omega) with f|f|f
    · exact Or.inl (by rwa [← f])
    · subst a
      obtain ⟨b,u,v⟩ := abrir z t
      exact Or.inr (by rwa [show 9*k+2=b by unfold Baja at u; omega])
    subst a
    obtain ⟨b,u,v⟩ := abrir (show Baja (12*k+2) (6*k+1) from Or.inl ⟨by omega,by omega⟩) t
    left
    apply paso (deTres k)
    rcases (show b=8*k+1 ∨ b=6*k+1 by unfold Baja at u; omega) with f|f
    · rwa [← f]
    exact dobleD (by omega) (by omega) v
  rintro (v|v)
  · exact paso i v
  exact paso d (paso z v)

theorem recursiva (k : Nat) (h : Nueva (16*k+3)) : Nueva (6*k+1) := by
  obtain ⟨s,w,t⟩ := h
  exact ⟨s,((tercera k).mp w).resolve_left t,
    fun v => t (paso (deTres k) (dobleD (by omega) (by omega) v))⟩

theorem necesaria {a : Nat} (p : 0<a) (g : Nueva a) :
    a%16=11 ∨ a%32=23 ∨ ∃ k, a=16*k+3 ∧ Nueva (6*k+1) := by
  have u : a%2≠0 := fun h => par p h g
  have q : a%4≠1 := fun h => unoCuatro h g
  by_cases z : a%8=7
  · exact Or.inr (Or.inl (siete z g))
  by_cases w : a%16=11
  · exact Or.inl w
  have e : a=16*(a/16)+3 := by omega
  exact Or.inr (Or.inr ⟨a/16,e,recursiva _ (by rwa [← e])⟩)

theorem ocho {a : Nat} (p : 0<a) (g : Nueva a) :
    a%16=11 ∨ a%32=23 ∨ a%32=19 := by
  rcases necesaria p g with v|v|⟨k,rfl,w⟩
  · exact Or.inl v
  · exact Or.inr (Or.inl v)
  have : (6*k+1)%4≠1 := fun h => unoCuatro h w
  omega

theorem quitar {H x s : Nat} (p : ¬Nueva (iterar H x)) (w : Hojas (H+1) x s) :
    Hojas H x s := by
  obtain ⟨j,v,u⟩ := w
  by_cases t : j≤H
  · exact ⟨j,t,u⟩
  rw [show j=H+1 by omega,sumar] at u
  exact ⟨H,Nat.le_refl _,Classical.byContradiction fun g => p ⟨s,u,g⟩⟩

theorem primera {H x y : Nat} (p : 0<x) (q : 0<y)
    (u : ¬Cruce H x y) (v : Cruce (H+1) x y) :
    Nueva (iterar H x) ∨ Nueva (iterar H y) := by
  obtain ⟨s,r,t⟩ := (equivalencia p q).mp v
  apply Classical.byContradiction
  intro d
  exact u ((equivalencia p q).mpr
    ⟨s,quitar (fun h => d (Or.inl h)) r,quitar (fun h => d (Or.inr h)) t⟩)

#print axioms primera
#print axioms siete
#print axioms tercera
#print axioms necesaria
#print axioms ocho
end FechasTerminales
