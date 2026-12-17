/- Marcha inversa desde p_n. Cada continuación elige una sola clase módulo 3. -/
import PrecioMitad
namespace GiroIzquierdo
open AristasMitad VecinasPrefijo FuenteTerminal
variable {M x y n : Nat}

theorem origen (n : Nat) : Vivo (24*n+16) (16*n+11) :=
  ⟨by omega,by omega,by omega,⟨_,marca n,by omega⟩,by omega⟩

theorem sinEntrada (h : x%3=0 ∨ (x%3=1 ∧ 3*M+1<4*x)) : ¬Paso M y x := by
  unfold Paso
  omega

theorem arriba (m : 2≤M) (g : Vivo M x) (h : x%3=1) (e : 4*x≤3*M+1) :
    Paso M ((4*x-1)/3) x ∧ Vivo M ((4*x-1)/3) := by
  obtain ⟨a,b,o,_,_⟩ := g
  have f : FinImpar ((4*x-1)/3) (2*x+1) :=
    ⟨1,((4*x-1)/3+1)/2,by omega,by omega,by omega⟩
  exact ⟨⟨by omega,by omega,b,Or.inl ⟨by omega,by omega,by omega⟩⟩,
    by omega,by omega,by omega,⟨_,f,by omega⟩,by omega⟩

theorem abajo (g : Vivo M x) (h : x%3=2) :
    Paso M ((2*x-1)/3) x ∧
    (Vivo M ((2*x-1)/3) ↔ 3*M+2<4*x) ∧
    (4*x≤3*M+2 → Escapa M x) := by
  obtain ⟨a,b,o,⟨F,d,r⟩,_⟩ := g
  have e : 3*((2*x-1)/3)+1=2*x := by omega
  have p : Paso M ((2*x-1)/3) x :=
    ⟨by omega,by omega,b,Or.inr e⟩
  refine ⟨p,⟨fun v => ?_, fun l => ?_⟩,fun u => ?_⟩
  · have := v.1
    omega
  · exact ⟨by omega,by omega,by omega,⟨_,conservar d e,r⟩,by omega⟩
  · exact ⟨_,.vuelta (red p),by omega⟩

theorem pasoUnico (h : M=24*n+16) (g : Vivo M x) :
    (∃ y, Paso M y x ∧ Vivo M y) ↔
    (4*x≤3*M+1 ∧ x%3=1) ∨ (3*M+1<4*x ∧ x%3=2) := by
  constructor
  · rintro ⟨y,p,v⟩
    have := v.1
    unfold Paso at p
    omega
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact ⟨_,arriba (by omega) g b a⟩
  · exact ⟨_,(abajo g b).1,(abajo g b).2.1.mpr (by omega)⟩

end GiroIzquierdo
#print axioms GiroIzquierdo.origen
#print axioms GiroIzquierdo.sinEntrada
#print axioms GiroIzquierdo.arriba
#print axioms GiroIzquierdo.abajo
#print axioms GiroIzquierdo.pasoUnico
