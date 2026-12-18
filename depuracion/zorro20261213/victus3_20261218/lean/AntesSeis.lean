import OnceSeis

/-! Entre las fechas 0 y h−1 inclusive, el primer cupo con éxito
es al menos 11, y se alcanza precisamente en una clase de k. -/
namespace AntesSeis
open Salidas Reinicios FechaImpar IdentidadBase CuatroImpares
open RelojSeis BandaImpar
set_option maxHeartbeats 18000000
variable {k l m j z i d : Nat}

theorem primer_centro (tr : Todo l (Z k) z) (mn : m<n (P k))
    (it : iterar j m=3*z+2) (p : peso j m≤39+l) :
    k%243=99 ∧ peso j m=39+l := by
  have t : Todo l (RachaInversa.Y OnceSeis.datos k) (3*z+2) := by
    have e : RachaInversa.Y OnceSeis.datos k=3*Z k+2 := by
      change 5601506796893237+3^34*k=3*Z k+2
      unfold Z
      omega
    rw [e]
    exact derecha tr
  have s : m<RachaInversa.N OnceSeis.datos k := by
    change m<1076885558738335+3206175906594816*k
    unfold n P at mn
    omega
  obtain ⟨i,_,f,g,u⟩ :=
    DesvioImpar.sin_desvio OnceSeis.bien OnceSeis.desvios t s it p
  have r := AdelantoImpar.correcto ⟨243,99,99⟩ 64 (v:=k) (t:=0) (c:=1)
    OnceSeis.directa s u g
  have q := r.2
  simp [AdelantoImpar.Admitido] at q
  exact ⟨q,by have := r.1; omega⟩

theorem directa (r : k%243=99) :
    ∃ a, 0<a ∧ a<n (P k) ∧ iterar 17 a=n (P k) ∧ peso 17 a=11 := by
  let v := k/243
  have f : k=99+243*v := by unfold v; omega
  have a := Reinicios.alzar 17 235651173875060415 (2^42*v)
  rw [show iterar 17 235651173875060415=318488300311625119 by decide +kernel,
      show peso 17 235651173875060415=11 by decide +kernel] at a
  unfold n P
  exact ⟨_,by omega,by omega,by rw [a.1]; omega,a.2⟩

theorem anteriores {q : Nat} (tr : Todo l (Z k) (4*q+2)) (pos : 1≤l)
    (prev : i<44+l) (cupo : d≤11) :
    Llega (n (P k)) i d ↔ d=11 ∧ k%243=99 := by
  constructor
  · rintro ⟨m,j,_,mn,it,p⟩
    obtain ⟨j',eq,w⟩ := IntervaloImpar.prolongar it (by omega : i≤43+l)
    obtain ⟨a,b,_⟩ := ambos tr
    have r := grande tr pos
    obtain ⟨u,_,f,g⟩ := OptimaSeis.mitad (eq.trans a) mn (by omega) (by omega)
    rw [show 2*(6*q+4)=3*(4*q+2)+2 by omega] at f
    have h := primer_centro tr mn f (by omega)
    exact ⟨by omega,h.1⟩
  rintro ⟨rfl,r⟩
  obtain ⟨m,p,q0,t,h⟩ := directa r
  exact ⟨m,17+i,p,q0,by rw [sumar,t],by rw [junta,h,t]; omega⟩

end AntesSeis
#print axioms AntesSeis.primer_centro
#print axioms AntesSeis.directa
#print axioms AntesSeis.anteriores
