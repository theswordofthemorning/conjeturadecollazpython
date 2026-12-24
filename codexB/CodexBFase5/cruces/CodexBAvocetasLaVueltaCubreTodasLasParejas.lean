import CodexBAvocetasLaVueltaExactaDeLaDistinta

/- Codex B · R972 · Avocetas. Antes de volver se recorren una sola vez todas las posiciones unitarias del trío ampliado y se visita toda pareja de numerador unitario. -/
namespace CodexBAvocetasLaVueltaCubreTodasLasParejas
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBVentanaTernaria (largo periodo potencia)
open CodexBAvocetasElOrdenCompletoDelDos (divide_orden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s : ℕ} {f g : Fila}
open CodexBAvocetasLaPosicionDistinta (Punto Distinta Sale tres una)
open CodexBAvocetasElCambioQueSeElige (par crea interior activa sale)
open CodexBAvocetasLosTresDigitosDeUnaVuelta (Flecha escala)
open CodexBAvocetasDividirDentroDeTresPisos (giro queda resto origen coincide flecha)
open CodexBAvocetasTransportarLosTresBits (avanza alternativa)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasLaVueltaExactaDeLaDistinta (vuelta paso suma dentro inversa caracteriza regreso)
theorem todas (p : Punto (3^k) z) (q : Punto (3^k) y) :
    ∃ n<2*3^k, vuelta (3^k) z n=y := by
  obtain ⟨a,v,t⟩ := potencia p.2 k
  obtain ⟨b,u,h⟩ := potencia q.2 k
  let n := a+largo k-b
  have s : 2^n*y≡z [MOD 3^(k+1)] := by
    apply (h.symm.mul_left _).trans
    rw [←pow_add 2 n b,show n+b=a+largo k by unfold n;omega,pow_add 2 a (largo k)]
    exact ((periodo k).mul_left (2^a)).trans (by rw [mul_one];exact t)
  refine ⟨n%largo k,Nat.mod_lt _ (show 0<largo k by unfold largo;positivity),?_⟩
  exact (caracteriza p q _).mpr
    (((CodexBVentanaTernaria.recorta n k).mul_right _).trans s)

theorem distintas (p : Punto (3^k) z) (v : i<j) (l : j<2*3^k) :
    vuelta (3^k) z i≠vuelta (3^k) z j := by
  intro e
  have t : vuelta (3^k) (vuelta (3^k) z i) (j-i)=vuelta (3^k) z i := by
    rw [←suma,Nat.add_sub_of_le v.le,e]
  have := Nat.le_of_dvd (by omega : 0<j-i)
    ((regreso (dentro (impar_D _) p i) _).mp t)
  omega

theorem cubre (u : 3∣3^k) (p : Punto (3^k) z) (v : x%3≠0) (l : x<2*3^k) :
    ∃ n<2*3^k, par (3^k) (vuelta (3^k) z n)=x := by
  by_cases a : 2*x≤3*3^k
  · obtain ⟨n,b,h⟩ := todas p (y:=x) ⟨by omega,v⟩
    exact ⟨n,b,by rw [h,par,ite_eq_left a]⟩
  obtain ⟨n,b,h⟩ := todas p (y:=x+3^k) ⟨by omega,by omega⟩
  exact ⟨n,b,by rw [h,par,ite_eq_right (by omega)];omega⟩

end CodexBAvocetasLaVueltaCubreTodasLasParejas
#print axioms CodexBAvocetasLaVueltaCubreTodasLasParejas.todas
#print axioms CodexBAvocetasLaVueltaCubreTodasLasParejas.distintas
#print axioms CodexBAvocetasLaVueltaCubreTodasLasParejas.cubre
