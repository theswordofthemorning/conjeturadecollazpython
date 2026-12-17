/- El precio de unir dos vecinos bajo techo, distinto del de alcanzar
   un menor cualquiera. Las aristas de banda son hipótesis explícitas. -/
import LazoFuente
import FamiliaTecho
namespace TechoLazo
open TechoTerminal MinimosTecho BandaLazo LazoFuente
variable {M Y x a b q : Nat}

inductive DesdeUno (Y M : Nat) : Nat → Prop where
  | raiz : DesdeUno Y M 1
  | camino {x y : Nat} : DesdeUno Y M x → Red M x y → DesdeUno Y M y
  | derecha {q : Nat} : q%24=19 → Y≤q → q≤384*Y →
      DesdeUno Y M (4*q-2) → DesdeUno Y M (4*q-1)
  | izquierda {q : Nat} : q%24=19 → Y≤q → q≤384*Y →
      DesdeUno Y M (4*q-1) → DesdeUno Y M (4*q-2)

def Color (Y M a : Nat) := DesdeUno Y M (2*a-1)

theorem respeta : PasosLazo.Respeta (Color Y M) M :=
  fun {_ _} h => ⟨fun p => .camino p h,fun p => .camino p (.vuelta h)⟩

theorem par (h : 2304*Y≤M) (p : q%24=19) (b : q≤384*Y) :
    Red M (4*q-2) (2*q-1) := .baja (by omega) (by omega) (Or.inl ⟨by omega,by omega⟩)

theorem banda (h : 2304*Y≤M) : Zona (Color Y M) Y := by
  intro q p l u
  unfold Iguales Color
  rw [show 2*(2*q)-1=4*q-1 by omega]
  have r := par h p u
  exact ⟨fun t => .derecha p l u (.camino t (.vuelta r)),
    fun t => .camino (.izquierda p l u t) r⟩

theorem conecta (h : 2304*Y≤M) (p : 0<x) (b : 517*(x+1)≤1536*Y) :
    DesdeUno Y M x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x%2=0
    · exact .camino (ih (x/2) (by omega) (by omega) (by omega))
        (.vuelta (.baja p (by omega) (Or.inl ⟨e,rfl⟩)))
    have t := Bajar.domina sube Bajar.baja respeta h (banda h)
      ((x+1)/2) (by omega) (by omega)
    have v := t.mpr DesdeUno.raiz
    unfold Color at v
    rwa [show 2*((x+1)/2)-1=x by omega] at v

def Cruza (Y M q : Nat) :=
  q%24=19 ∧ Y≤q ∧ q≤384*Y ∧ ¬Red M (4*q-2) (4*q-1)

theorem cortar (h : 2304*Y≤M) (positivo : 0<M) (t : DesdeUno Y M x) (g : ¬Red M 1 x) :
    ∃ q, Cruza Y M q ∧ Datos q ∧ (Red M x (4*q-2) ∨ Red M x (4*q-1)) := by
  induction t with
  | raiz => exact False.elim (g (.base (by decide) positivo))
  | camino t r ih =>
    obtain ⟨q,e,d,u⟩ := ih (fun p => g (.unir p r))
    exact ⟨q,e,d,u.imp (Red.unir (.vuelta r)) (Red.unir (.vuelta r))⟩
  | @derecha q p l u t ih =>
    by_cases b : Red M (4*q-2) (4*q-1)
    · obtain ⟨k,e,d,w⟩ := ih (fun a => g (.unir a b))
      exact ⟨k,e,d,w.imp (Red.unir (.vuelta b)) (Red.unir (.vuelta b))⟩
    exact ⟨q,⟨p,l,u,b⟩,localiza (Or.inr (Or.inr p)),Or.inr (.base (by omega) (by omega))⟩
  | @izquierda q p l u t ih =>
    by_cases b : Red M (4*q-2) (4*q-1)
    · obtain ⟨k,e,d,w⟩ := ih (fun a => g (.unir a (.vuelta b)))
      exact ⟨k,e,d,w.imp (Red.unir b) (Red.unir b)⟩
    exact ⟨q,⟨p,l,u,b⟩,localiza (Or.inr (Or.inr p)),Or.inl (.base (by omega) (by omega))⟩

theorem testigo (h : 2304*Y≤M) (p : 0<x) (b : 517*(x+1)≤1536*Y)
    (g : ¬Red M x 1) :
    ∃ q, Cruza Y M q ∧ Datos q ∧ (Red M x (4*q-2) ∨ Red M x (4*q-1)) :=
  cortar h (by omega) (conecta h p b) (fun r => g (.vuelta r))

theorem extremo (k : Nat) (h : 2304*Y≤9^(k+1)) (b : 2^(2*k+3)≤Y) :
    ∃ q, Cruza Y (9^(k+1)) q ∧ Datos q := by
  have e := FamiliaTecho.masUno k 0
  rw [show 12*0+1=1 by decide,Nat.mul_one] at e
  have := FamiliaTecho.claseDoce k 0
  obtain ⟨q,f,d,_⟩ := testigo (x:=FamiliaTecho.origen k 0) h (by omega) (by omega)
    (sinUno (FamiliaTecho.separa k 0))
  exact ⟨q,f,d⟩

#print axioms conecta
#print axioms cortar
#print axioms testigo
#print axioms extremo
end TechoLazo
