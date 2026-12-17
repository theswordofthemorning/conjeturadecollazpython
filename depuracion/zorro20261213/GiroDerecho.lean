/- Observaciones en d_n y en las imágenes de D. Una continuación
   pasa por una o dos aristas. El punto de llegada vuelve a ser impar. -/
import GiroIzquierdo
namespace GiroDerecho
open AristasMitad VecinasPrefijo FuenteTerminal TerminalesHuella
variable {M x y z F : Nat}

def Zona (M x : Nat) := 2≤M ∧ M<2*x ∧ x≤M ∧ x%2=1

theorem origen (n : Nat) : Zona (24*n+16) (18*n+13) := by
  unfold Zona
  omega

theorem directo (a : Zona M x) (h : 2*M<3*x+1) (b : x%4=1) :
    (Vivo M x ↔ x%8=1) ∧
    (x%8=1 → Paso M x ((3*x+1)/4) ∧ Zona M ((3*x+1)/4)) := by
  obtain ⟨u,v,w,o⟩ := a
  have d : FinImpar x (3*((x+1)/2)) := ⟨1,_,by omega,by omega,rfl⟩
  refine ⟨⟨fun t => ?_,fun g => ?_⟩,fun g => ?_⟩
  · obtain ⟨F,f,r⟩ := t.2.2.2.1
    have := TerminalesHuella.unico d f
    omega
  · exact ⟨v,w,o,⟨_,d,by omega⟩,fun _ => h⟩
  · exact ⟨⟨by omega,w,by omega,Or.inl ⟨by omega,b,by omega⟩⟩,u,by omega,by omega,by omega⟩

theorem parar (h : 2*M<3*x+1) (b : x%4=3) :
    ¬Paso M x y := by
  unfold Paso
  omega

theorem intermedio (a : Vivo M x) (h : 3*x+1≤2*M) (e : 2*y=3*x+1) :
    Paso M x y ∧ Vivo M y ∧ 2*M<3*y+1 ∧ x<y := by
  obtain ⟨v,w,o,⟨F,f,r⟩,u⟩ := a
  obtain ⟨G,g,_⟩ := VecinasPrefijo.existe y
  have j := TerminalesHuella.unico f (conservar g e.symm)
  refine ⟨⟨by omega,w,by omega,Or.inr e.symm⟩,?_,by omega,by omega⟩
  exact ⟨by omega,by omega,by omega,⟨_,g,by omega⟩,by omega⟩

theorem doble (a : Zona M x) (h : 3*x+1≤2*M) (b : x%8=3) :
    (Vivo M x ↔ x%16=11) ∧
    (x%16=11 → ∃ y, Paso M x y ∧ Vivo M y ∧ x<y ∧
        Paso M y ((9*x+5)/8) ∧ Zona M ((9*x+5)/8)) := by
  obtain ⟨u,v,w,o⟩ := a
  have d : FinImpar x (9*((x+1)/4)) := ⟨2,(x+1)/4,by omega,by omega,by omega⟩
  have t : x%16=11 → Vivo M x :=
    fun g => ⟨v,w,o,⟨_,d,by omega⟩,by omega⟩
  refine ⟨⟨fun k => ?_,t⟩,fun g => ?_⟩
  · obtain ⟨F,f,r⟩ := k.2.2.2.1
    have := TerminalesHuella.unico d f
    omega
  · obtain ⟨p,q,l,m⟩ := intermedio (t g) h (y:=(3*x+1)/2) (by omega)
    exact ⟨_,p,q,m,⟨by omega,by omega,by omega,Or.inl ⟨by omega,by omega,by omega⟩⟩,
      u,by omega,by omega,by omega⟩

theorem pararDoble (a : Vivo M x) (h : 3*x+1≤2*M) (b : x%8=7) :
    ∃ y, Paso M x y ∧ Vivo M y ∧ x<y ∧ ∀ z, ¬Paso M y z := by
  obtain ⟨p,q,l,m⟩ := intermedio a h (y:=(3*x+1)/2) (by omega)
  exact ⟨_,p,q,m,fun _ => parar l (by omega)⟩

end GiroDerecho
#print axioms GiroDerecho.origen
#print axioms GiroDerecho.directo
#print axioms GiroDerecho.parar
#print axioms GiroDerecho.intermedio
#print axioms GiroDerecho.doble
#print axioms GiroDerecho.pararDoble
