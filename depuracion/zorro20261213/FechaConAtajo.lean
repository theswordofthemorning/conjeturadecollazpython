/- Se pueden fijar simultáneamente una clase ternaria del índice y
   la primera fecha del criterio propio, y conservar el atajo. -/
import AislamientoCero
namespace FechaConAtajo
open AtajoDerecho PrimerCodigo InduccionImpares EntrarBloques

theorem clases (D M p₀ c : Nat) :
    ∃ p, M≤p ∧ Elegido (2*p+1) ∧ (∃ m, p=p₀+3^c*m) ∧
      (0<D → AislamientoCero.Grande p) ∧ ∀ H, BajaPropia (2*p+1) H ↔ D≤H := by
  obtain ⟨p,t,v,u,h,e,d,z,q⟩ := ParametrosCodigo.progresion (D/3) (D%3) M p₀ c (by omega)
  refine ⟨p,h,elegido d,q,fun y => AislamientoCero.alto d (by omega) (by omega),?_⟩
  intro H
  constructor
  · intro w
    exact Nat.le_of_not_gt (fun l => FechaElegida.inferior d (by omega) (by omega) w)
  intro l
  exact FechaElegida.superior d (by omega) z (by omega)

theorem base (a : Nat) : ∃ p q, Enlace p a q := by
  induction a with
  | zero => exact ⟨12,7,uno.mpr (by decide)⟩
  | succ a ih =>
    obtain ⟨p,q,u,e,f⟩ := ih
    refine ⟨285*p+71,190*q+49,95*u,?_,?_⟩
    · rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^a) 95]
      omega
    rw [show a+1+2=a+2+1 by omega,Nat.pow_succ',Nat.mul_assoc,
      Nat.mul_left_comm (2^(a+2)) 95]
    omega

theorem desplazar {p a q : Nat} (e : Enlace p a q) (m : Nat) :
    Enlace (p+3^(a+3)*m) a (q+2^(a+4)*m) := by
  obtain ⟨u,b,d⟩ := e
  refine ⟨u+108*m,?_,?_⟩
  · rw [Nat.pow_add, Nat.mul_add (3^a),Nat.mul_left_comm (3^a) 108,
      Nat.mul_right_comm (3^a) (3^3)]
    omega
  rw [show a+4=a+2+2 by omega,Nat.pow_add 2 (a+2),Nat.mul_add (2^(a+2)),
    Nat.mul_left_comm (2^(a+2)) 108, Nat.mul_right_comm (2^(a+2)) (2^2)]
  omega

theorem fechas (D M a : Nat) :
    ∃ p q, M≤p ∧ Elegido (2*p+1) ∧ Enlace p a q ∧
      Menor (2*p+1) (p+1) (a+1) ∧ ∀ H, BajaPropia (2*p+1) H ↔ D≤H := by
  obtain ⟨p₀,q,b⟩ := base a
  obtain ⟨p,h,y,⟨m,rfl⟩,_,w⟩ := clases D M p₀ (a+3)
  have u := desplazar b m
  exact ⟨_,_,h,y,u,atajo u (by omega) (by omega),w⟩

theorem unPaso (D M : Nat) (g : 0<D) :
    ∃ p, M≤p ∧ Elegido (2*p+1) ∧ (∀ H, Menor (2*p+1) (p+1) H ↔ 1≤H) ∧
      ∀ H, BajaPropia (2*p+1) H ↔ D≤H := by
  obtain ⟨p,h,f,⟨m,l⟩,u,w⟩ := clases D M 12 3
  exact ⟨p,h,f,AislamientoCero.exacto (u g) (by omega),w⟩

end FechaConAtajo
#print axioms ParametrosCodigo.progresion
#print axioms FechaConAtajo.clases
#print axioms FechaConAtajo.base
#print axioms FechaConAtajo.desplazar
#print axioms FechaConAtajo.fechas
#print axioms FechaConAtajo.unPaso
