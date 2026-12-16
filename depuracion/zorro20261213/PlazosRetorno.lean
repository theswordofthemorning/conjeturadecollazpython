/- Cuatro encuentros y el exponente 129. Las exclusiones que certifican
   minimalidad se mantienen como hipótesis numéricas explícitas. -/
import RetornoVentanas
import ComunesVentanas
namespace PlazosRetorno
open Salidas RaicesGrafo HuellaPrefijo VecinasPrefijo InduccionVecinas
open InduccionTresClases RetornoVentanas MinimosVentanas

-- 0 indica P, 1 indica D y r+2 indica V con a+1=2^r v, v impar.
def avanza (a : Nat) : Nat → Option Nat
  | 0 => if a%2=0 then some (a/2) else none
  | 1 => if 1<a ∧ a%4=1 then some ((3*a+1)/4) else none
  | r+2 =>
    let v := (a+1)/2^r
    if 1<a ∧ a%2=1 ∧ a+1=2^r*v ∧ v%2=1 ∧ 3^r*v%4=1 then some (a/2) else none

theorem valido {a b c : Nat} (h : avanza a c=some b) : Baja a b := by
  cases c with
  | zero =>
    simp only [avanza] at h
    split at h
    · simp at h; exact Or.inl ⟨by omega,by omega⟩
    contradiction
  | succ c =>
    cases c with
    | zero =>
      simp only [avanza] at h
      split at h
      · simp at h; exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
      contradiction
    | succ r =>
      simp only [avanza] at h
      split at h
      · next p =>
        simp at h
        obtain ⟨g,u,e,v,t⟩ := p
        exact Or.inr (Or.inr (Or.inr ⟨g,u,by omega,_,⟨r,_,e,v,rfl⟩,t⟩))
      contradiction

def ruta (impar : Bool) : List Nat → Nat → Option Nat
  | [],a => if impar then (if a%2=1 then some (T a) else none) else some a
  | c::r,a => (avanza a c).bind (ruta impar r)

theorem certifica {r a b f} (h : ruta f r a=some b) : Desde a b := by
  induction r generalizing a with
  | nil =>
    cases f with
    | false => simp [ruta] at h; subst b; exact base _
    | true =>
      simp only [ruta,if_true] at h
      split at h
      · simp at h; exact ⟨0,a,.fin _,Or.inr (Or.inl ⟨by omega,h.symm⟩)⟩
      contradiction
  | cons c r ih =>
    cases p : avanza a c with
    | none => simp [ruta,p] at h
    | some w =>
      simp [ruta,p] at h
      exact bajar (valido p) (ih h)

def indice (u : Nat) := 604731407530069+2^128*u

theorem ambos {k b l w i j H : Nat} (p : iterar i (9*k+2)=iterar i (81*k+20))
    (g : l<k) (a : Lado l w) (h : Desde (iterar i (9*k+2)) b)
    (v : Desde (iterar j w) b) (r : i≤H) (s : j≤H) : Completa k H := by
  have q : Desde (iterar i (81*k+20)) b := p ▸ h
  exact Or.inl ⟨⟨l,w,g,a,b,⟨i,r,h⟩,j,s,v⟩,⟨l,w,g,a,b,⟨i,r,q⟩,j,s,v⟩⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem siete {H : Nat} (h : 7≤H) : Completa (indice 495) H := by
  let l := 166172634377440332304962252962682464760542
  let b := 1821203626965760837624357836338531439840895
  refine Or.inr ⟨⟨b,⟨7,h,?_⟩,3,by omega,?_⟩,Or.inl
    ⟨l,81*l+20,by decide +kernel,Or.inr rfl,9*indice 495+2,⟨0,by omega,base _⟩,7,h,?_⟩⟩
  · exact certifica (r:=[1,3,0,4,1]) (f:=false) (by decide +kernel)
  · exact certifica (r:=[1,4,1,1,1,1]) (f:=false) (by decide +kernel)
  exact certifica (r:=[1,3,0,1,1,4,1]) (f:=true) (by decide +kernel)

theorem cuarentaNueve {H : Nat} (h : 49≤H) : Completa (indice 885) H := by
  let l := 99032176043121006121139120295827018523515
  let b := 2784809572791094621303454814052774903033855
  refine ambos (l:=l) (w:=81*l+20) (i:=25) (j:=49) (b:=b)
    (by decide +kernel) (by decide +kernel) (Or.inr rfl) ?_ ?_ (by omega) h
  · exact certifica (r:=[4,1,1,4,1,1,0,1]) (f:=false) (by decide +kernel)
  exact certifica (r:=[4,1,1,3,0,15]) (f:=false) (by decide +kernel)

theorem primeraSalida {H : Nat} (h : 168≤H) : Completa (indice 603) H := by
  let l := 77268370502914421527859135261896432004966
  refine ambos (l:=l) (w:=81*l+20) (i:=168) (j:=0) (b:=81*l+20)
    (by decide +kernel) (by decide +kernel) (Or.inr rfl) ?_ (base _) h (by omega)
  exact certifica (r:=[1]) (f:=true) (by decide +kernel)

theorem segundaSalida {H : Nat} (h : 185≤H) : Completa (indice 851) H := by
  let l := 248703363441793818762765896170881319428288
  refine ambos (l:=l) (w:=9*l+2) (i:=185) (j:=0) (b:=9*l+2)
    (by decide +kernel) (by decide +kernel) (Or.inl rfl) ?_ (base _) h (by omega)
  exact certifica (r:=[1,1,1]) (f:=true) (by decide +kernel)

theorem plazos : plazo (indice 495)=163 ∧ plazo (indice 603)=164 ∧
    plazo (indice 851)=164 ∧ plazo (indice 885)=164 := by decide +kernel

theorem acortar {k H J : Nat} (h : J≤H) (s : Doble k H) : Doble k J :=
  ⟨fun a => s.1 (CuarentaQuince.crece h a),fun a => s.2 (CuarentaQuince.crece h a)⟩

theorem umbral {k H J : Nat} (l : J≤H) (s : Sin k H J)
    (p : ∀ {n}, J+1≤n → Completa k n) (n : Nat) : Completa k n ↔ J+1≤n := by
  refine ⟨?_,p⟩
  intro c
  apply Nat.le_of_not_lt
  intro t
  have a := acortar (by omega : n≤J) (doble l s)
  rcases c with ⟨q,_⟩|⟨_,q|q⟩
  · exact a.1 q
  · exact a.1 q
  exact a.2 q

theorem cuatro (a : Sin (indice 495) 163 6) (b : Sin (indice 603) 167 167)
    (c : Sin (indice 851) 184 184) (d : Sin (indice 885) 164 48) (H : Nat) :
    (Completa (indice 495) H ↔ 7≤H) ∧ (Completa (indice 603) H ↔ 168≤H) ∧
    (Completa (indice 851) H ↔ 185≤H) ∧ (Completa (indice 885) H ↔ 49≤H) :=
  ⟨umbral (by decide) a siete H,umbral (by decide) b primeraSalida H,
    umbral (by decide) c segundaSalida H,umbral (by decide) d cuarentaNueve H⟩

theorem minimo (s : Sin (indice 603) 167 167 ∨ Sin (indice 851) 184 184) :
    Minimo 604731407530069 129 := by
  rcases s with p|p
  · exact borde (d:=128) (u:=603) (k:=indice 603) (H:=164)
      ComunesVentanas.uniforme rfl (by decide) plazos.2.1
      (acortar (by decide) (doble (by decide) p))
  exact borde (d:=128) (u:=851) (k:=indice 851) (H:=164)
    ComunesVentanas.uniforme rfl (by decide) plazos.2.2.1
    (acortar (by decide) (doble (by decide) p))

#print axioms certifica
#print axioms siete
#print axioms cuarentaNueve
#print axioms primeraSalida
#print axioms segundaSalida
#print axioms plazos
#print axioms cuatro
#print axioms minimo
end PlazosRetorno
