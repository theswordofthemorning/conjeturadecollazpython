import CodexBProyectaEntradas

/- Codex B · Dos patrones trasladables tienen la misma clase de
   entrada, salvo que se intercambien 3 y 7. Los sellos de las dos
   posiciones correspondientes coinciden en doce tritos. -/
namespace CodexBFijaLasClaves
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBPatronPropio CodexBRecuperaLaEntrada
open CodexBSelloDeEntrada CodexBClavesDeEntrada CodexBProyectaEntradas
open CodexBCambiaTresSiete (Parecidas)
open CodexBDesplazaIndice (alza)
open CodexBNudoDeV (En dentro)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes posibles anclas
variable {r s t d k x y : ℕ}

def cambio (r s d : ℕ) := (clave (sello s (P s d))+19683-clave (sello r r))%19683

theorem lineal (r t : ℕ) : clave (sello r (P r t))=(sello r r/27+2^28*t)%19683 := by
  rw [clave,alza,Nat.add_mul_div_left _ _ (by decide : 0<27)]

theorem corre (r s t d : ℕ) :
    clave (sello s (P s (t+d)))=(clave (sello r (P r t))+cambio r s d)%19683 := by
  rw [cambio,lineal,lineal,lineal,clave]
  omega

theorem fijo (p : Padre r) (q : Padre s) (h : Identicos r s d) : cambio r s d=0 := by
  apply rigido (d:=cambio r s d) _ (Nat.mod_lt _ (by decide))
  intro k g
  obtain ⟨t,a,rfl⟩ := ancla p g
  rw [←corre]
  exact (dentro_de_tabla q ⟨_,(entradas p q h t).mp a,rfl⟩).1

theorem mismo (p : Padre r) (q : Padre s) (h : Identicos r s d) (t : ℕ) :
    clave (sello r (P r t))=clave (sello s (P s (t+d))) := by
  rw [corre,fijo p q h,add_zero,clave,Nat.mod_mod]

theorem envia (p : Padre r) (q : Padre s) (h : Identicos r s d) (a : Clave r k) :
    senal (s%9) k := by
  obtain ⟨t,f,rfl⟩ := a
  rw [mismo p q h]
  exact (dentro_de_tabla q ⟨_,(entradas p q h t).mp f,rfl⟩).2

def Implica (i j : ℕ) :=
    (i=0 → j=0) ∧ (i=1 → j=1 ∨ j=3 ∨ j=7) ∧ (i=3 ∨ i=7 → j=3 ∨ j=7)

theorem reconoce_clase (p : Padre r) (q : Padre s) (h : Identicos r s d) :
    Implica (r%9) (s%9) := by
  obtain ⟨⟨p0,g0,h0⟩,⟨p1,g1,h1⟩,⟨p3,g3,h3⟩,⟨p7,g7,h7⟩⟩ := muestras
  refine ⟨fun e=>?_,fun e=>?_,fun e=>?_⟩
  · have a := por14 p p0 (by rwa [e])
    rw [e,h0] at a
    exact (envia p q h a).1 rfl
  · have a := por14 p p1 (by rwa [e])
    rw [e,h1] at a
    exact (envia p q h a).2.1 rfl
  rcases e with e|e
  · have a := por14 p p3 (by rwa [e])
    rw [e,h3] at a
    exact (envia p q h a).2.2 rfl
  have a := por14 p p7 (by rwa [e])
  rw [e,h7] at a
  exact (envia p q h a).2.2 rfl

theorem clase (p : Padre r) (q : Padre s) (h : Identicos r s d) :
    Parecidas (r%9) (s%9) := by
  obtain ⟨_,u⟩ := inversa q h
  have a := reconoce_clase p q h
  have b := reconoce_clase q p u
  have f := valida p
  have g := valida q
  unfold Implica at a b
  unfold CodexBCincoCopias.Valida at f g
  unfold Parecidas;omega

theorem doce (p : Padre r) (q : Padre s) (h : Identicos r s d) (t : ℕ) :
    sello r (P r t)%531441=sello s (P s (t+d))%531441 := by
  have a := mismo p q h t
  have b := CodexBDesplazaIndice.inicial (clase p q h)
  have e : sello r (P r t)%27=sello s (P s (t+d))%27 := by
    rw [alza,alza,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,b]
  unfold clave at a
  omega

end CodexBFijaLasClaves
#print axioms CodexBFijaLasClaves.fijo
#print axioms CodexBFijaLasClaves.mismo
#print axioms CodexBFijaLasClaves.clase
#print axioms CodexBFijaLasClaves.doce
