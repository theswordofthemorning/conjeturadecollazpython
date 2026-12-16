/- Plazos mínimos del criterio del grafo. -/
import TrioAislado
namespace MinimosCinco
open GrafoAnteriores CincoContactos TrioAislado

def Exito (k H : Nat) := Conecta k H (9*k+2) (81*k+20) ∨ Dos k H
def Optimo (k H : Nat) := Dos k H ∧ ∀ h, h<H → ¬Exito k h

theorem porX {k l H : Nat} (g : l<k) (d : Dos k H) (s : tres k l (9*k+2) (H-1)=true) :
    Optimo k H := by
  refine ⟨d,?_⟩
  intro h u r
  have p := pendiente (b:=81*k+20) s (h:=h) (by omega) g (Or.inr rfl) (by omega)
  exact r.elim p.1 (fun e => p.2 e.1)

theorem porY {k l H : Nat} (g : l<k) (d : Dos k H) (s : tres k l (81*k+20) (H-1)=true) :
    Optimo k H := by
  refine ⟨d,?_⟩
  intro h u r
  have p := pendiente (b:=9*k+2) s (h:=h) (by omega) g (Or.inl rfl) (by omega)
  exact r.elim (fun e => p.1 e.invertir) (fun e => p.2 e.2)

set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem a1221447 : completo 1221447 978261 98937227 28 98937227=true := by decide +kernel
private theorem p1221447 : completo 1221447 978261 98937227 28 8804351=true := by decide +kernel
private theorem q1221447 : completo 1221447 978261 98937227 28 79239161=true := by decide +kernel

theorem minimo1221447 : Optimo 1221447 29 := by
  apply porY (l:=978261) (by decide) indice1221447
  exact (show tres 1221447 978261 98937227 28=true from by
    unfold tres
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a1221447,p1221447⟩,q1221447⟩)

#print axioms minimo1221447

private theorem a1505305 : completo 1505305 1270101 121929725 38 121929725=true := by decide +kernel
private theorem p1505305 : completo 1505305 1270101 121929725 38 11430911=true := by decide +kernel
private theorem q1505305 : completo 1505305 1270101 121929725 38 102878201=true := by decide +kernel

theorem minimo1505305 : Optimo 1505305 39 := by
  apply porY (l:=1270101) (by decide) indice1505305
  exact (show tres 1505305 1270101 121929725 38=true from by
    unfold tres
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a1505305,p1505305⟩,q1505305⟩)

#print axioms minimo1505305

private theorem a1583331 : completo 1583331 593749 14249981 25 14249981=true := by decide +kernel
private theorem p1583331 : completo 1583331 593749 14249981 25 5343743=true := by decide +kernel
private theorem q1583331 : completo 1583331 593749 14249981 25 48093689=true := by decide +kernel

theorem minimo1583331 : Optimo 1583331 26 := by
  apply porX (l:=593749) (by decide) indice1583331
  exact (show tres 1583331 593749 14249981 25=true from by
    unfold tres
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a1583331,p1583331⟩,q1583331⟩)

#print axioms minimo1583331

private theorem a1629095 : completo 1629095 1374549 14661857 35 14661857=true := by decide +kernel
private theorem p1629095 : completo 1629095 1374549 14661857 35 12370943=true := by decide +kernel
private theorem q1629095 : completo 1629095 1374549 14661857 35 111338489=true := by decide +kernel

theorem minimo1629095 : Optimo 1629095 36 := by
  apply porX (l:=1374549) (by decide) indice1629095
  exact (show tres 1629095 1374549 14661857 35=true from by
    unfold tres
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a1629095,p1629095⟩,q1629095⟩)

#print axioms minimo1629095

private theorem a1913667 : completo 1913667 1724245 155007047 29 155007047=true := by decide +kernel
private theorem p1913667 : completo 1913667 1724245 155007047 29 15518207=true := by decide +kernel
private theorem q1913667 : completo 1913667 1724245 155007047 29 139663865=true := by decide +kernel

theorem minimo1913667 : Optimo 1913667 30 := by
  apply porY (l:=1724245) (by decide) indice1913667
  exact (show tres 1913667 1724245 155007047 29=true from by
    unfold tres
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a1913667,p1913667⟩,q1913667⟩)

#print axioms minimo1913667

end MinimosCinco
