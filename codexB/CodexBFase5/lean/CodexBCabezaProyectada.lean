import CodexBCriterioJ

/- Codex B · Un liderazgo finito por precio ya garantiza un trayecto
   finito de L*. No exige permanencia ni presupone que exista una fuga. -/
namespace CodexBCabezaProyectada
open Salidas Reinicios CodexBFranja CodexBProyectar CodexBEntorno
open CodexBArbolCima CodexBUmbralArbol CodexBLecturaCima CodexBCima
open CodexBRecorrido CodexBFila CodexBLimiteL CodexBMarcasComunes
variable {b P i m v x y K t : ℕ}

theorem entorno (g : Grande b K t) (a : Suave t) (u : 6∣t) (l : 3^(K+K)≤t) :
    Datos (b+3^K*t) (b+1) K t := by
  have w := l.trans (Nat.le_mul_of_pos_left t (by positivity : 0<3^K))
  refine ⟨by omega,by have := g.1;omega,by omega,?_,a,u,by omega⟩
  intro y _ _ j e q
  obtain ⟨z,r,_⟩ := g.baja (show Llega (b+3^K*t) j y from ⟨e,q⟩)
  exact (CodexBPesoArbol.profundidad (original r)).trans_lt g.1

theorem precio (r : Izquierda b i v) (p : (b+1)%2=0) :
    ∃ y, Admite y ∧ cima y=b+1 ∧ ∃ j, limite^[j] v=y := by
  let K := b+1
  let t := 6^(K+K)
  have l : 3^(K+K)≤t := Nat.pow_le_pow_left (by decide) _
  have g : Grande b K t :=
    ⟨by unfold K;omega,by have := Nat.lt_pow_self (show 1<6 by decide) (n:=K+K);unfold t K at *;omega⟩
  have u : 6∣t := dvd_pow_self 6 (show K+K≠0 by unfold K;omega)
  have h := entorno g (seis _) u l
  have w := r.1.1
  have c := posicion h (g.levanta w) (original w).1 rfl
  apply CodexBCimaProyectada.hasta_pie h c ((raiz g).lider r)
  have := dvd_mul_of_dvd_right u (3^K)
  omega

theorem ambos (q : P%2=0) (f : Fisico P m) (s : Precio P v) :
    ∃ y, cima y=P ∧ Coincide m v y ∧ Tramo (P-1) m y := by
  have u : P-1+1=P := by have := f.1;have := f.2.1;omega
  obtain ⟨_,h⟩ := s
  obtain ⟨y,p,e,g⟩ := precio h (by omega)
  have a : CodexBPrimerExceso.Lider (P-1) (P-1+1) m := by rw [u];exact f
  have t := CodexBCadenas.lider_hasta a p e
  obtain ⟨j,w,l⟩ := t
  exact ⟨y,e.trans u,⟨p,⟨j,w⟩,g⟩,j,w,l⟩

end CodexBCabezaProyectada

#print axioms CodexBCabezaProyectada.precio
#print axioms CodexBCabezaProyectada.ambos

