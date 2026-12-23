import CodexBComparacionDeRutas

/- Codex B · En cada componente de la red aparecen dos viajeros
   en orden contrario al de su desplazamiento. El número de enlaces
   entre ellos puede depender de la componente. -/
namespace CodexBInversionEnCadaClase
open Salidas (T iterar)
open IgualdadIdentitaria
open CodexBIdentidad (shortcut)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBCartografia (Coordenadas marca anota Ruta pega ventana)
open CodexBCoordenadasEn45 (registra)
open CodexBComparacionDeRutas (Inversion valor mide suma)
open CodexBDosBloquesEnUnaV (Invierte cruza)
variable {x a b i j p q y n : ℕ} {u : Coordenadas}
set_option maxRecDepth 34000
set_option maxHeartbeats 6200000

theorem en_padre (t : ℕ) : viajero (27+589824*(t+0)) := by
  rw [viajero,Nat.add_mul_mod_self_left]
  decide +kernel

attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes

theorem impar (g : 0<x) : ∃ y, y%2=1 ∧ y%3≠0 ∧ Identicos y x := by
  obtain ⟨t,_,f⟩ := CodexBFilasEnteras.cada (by decide : 0<6) g 0 0
  obtain ⟨d,l⟩ := f 0 le_rfl 1 (by decide)
  exact ⟨1+6*(t+0),by omega,by omega,(shortcut _ _).mpr ⟨d,d,l.symm⟩⟩

def Cruce (n a b : ℕ) := a<b ∧ ∃ u, Ruta (ventana 45) a b n u ∧ 0<valor u

theorem genera (c : viajero a) (d : viajero b) (e : Invierte y i j p q a b) :
    Cruce (i+1+j) a b := by
  have g := e.izquierdo.1.trans e.derecho.1.symm
  refine ⟨e.grande,_,registra c d g,?_⟩
  have h : anota a i b j (marca a i-marca b j) := ⟨g,rfl⟩
  rw [mide h,sub_pos,CodexBCosteDelUno.altura,CodexBCosteDelUno.altura,
    e.izquierdo.2,e.derecho.2]
  exact CodexBImparAntesDeInvertir.angulos e.lugar

theorem de_cualquiera (h : 0<x) (B : ℕ) :
    ∃ a b n, viajero a ∧ viajero b ∧ B<a ∧ Identicos b x ∧ Cruce n a b := by
  obtain ⟨y,g,r,e⟩ := impar h
  obtain ⟨i,j,p,q,_,K,F⟩ := cruza g r (by decide : 0<589824) 0 B 0
  obtain ⟨l,L,t,_,m⟩ := F K le_rfl
  have f := (m 0 le_rfl 27 (by decide) 0 le_rfl 27 (by decide)).2
  have G := f.derecho.1
  have E := (shortcut _ _).mpr ⟨_,1,G.trans (by rw [iterar,iterar] :
    T y = iterar 1 y)⟩
  exact ⟨_,_,_,en_padre l,en_padre t,by omega,identicos_trans E e,
    genera (en_padre l) (en_padre t) f⟩

theorem existe (h : viajero x) (B : ℕ) :
    ∃ a b n, viajero a ∧ viajero b ∧ B<a ∧ Identicos b x ∧ Cruce n a b :=
  de_cualquiera (by have := grande h;omega) B

theorem ramas (f : Cruce n a b) (p : viajero b) (h : viajero x)
    (g : Identicos b x) : ∃ R, Inversion R x := by
  obtain ⟨t,u,r,z⟩ := f
  obtain ⟨i,j,e⟩ := (shortcut _ _).mp g
  have k := registra p h e
  exact ⟨n+(i+1+j),a,b,_,_,_,_,t,le_rfl,by omega,pega r k,k,by rw [suma];linarith⟩

theorem todas (h : viajero x) : ∃ R, Inversion R x := by
  obtain ⟨_,_,_,_,v,_,g,f⟩ := existe h 0
  exact ramas f v h g

end CodexBInversionEnCadaClase
#print axioms CodexBInversionEnCadaClase.impar
#print axioms CodexBInversionEnCadaClase.genera
#print axioms CodexBInversionEnCadaClase.de_cualquiera
#print axioms CodexBInversionEnCadaClase.existe
#print axioms CodexBInversionEnCadaClase.ramas
#print axioms CodexBInversionEnCadaClase.todas
