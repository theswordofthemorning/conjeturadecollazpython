import CodexBAvocetasContraccion
import CodexBAvocetasSieteIdentidadesEnUnSoloOrigen

/- Codex B · R2126 · Avocetas. Fijando diez bits más, cada clase a
fecha dieciséis contiene una regla a veintiséis que usa sólo los dos
tritos del padre. La regla es la propia caída en esa fecha. -/
namespace CodexBAvocetasDiezBitsParaUnaCaidaEnVeintiseis
open Salidas (iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open CodexBAvocetasLasPrimerasImagenesMaximas (maximo)

theorem ajuste (n a m : ℕ) : ∃q<2^m, 2^m ∣ n+3^a*q := by
  have p : 0<2^m := by positivity
  have co : Nat.Coprime (3^a) (2^m) := Nat.Coprime.pow a m (by decide)
  obtain ⟨x,f,g⟩ := Nat.chineseRemainder co n 0
  let y := x+3^a*2^m*n
  have l : n≤y := (Nat.le_mul_of_pos_left _ (by positivity : 0<3^a*2^m)).trans
    (Nat.le_add_left ..)
  have e : n≡y [MOD 3^a] := f.symm.trans (by
    unfold y
    rw [Nat.ModEq,mul_assoc,Nat.add_mul_mod_self_left])
  have s : y≡0 [MOD 2^m] := by
    unfold y
    rw [mul_comm (3^a),mul_assoc,Nat.ModEq,Nat.add_mul_mod_self_left]
    exact g
  obtain ⟨q,t⟩ := (Nat.modEq_iff_dvd' l).mp e
  have v : n+3^a*q=y := by omega
  have z : q%2^m≡q [MOD 2^m] := Nat.mod_mod _ _
  refine ⟨q%2^m,Nat.mod_lt _ p,Nat.modEq_zero_iff_dvd.mp ?_⟩
  exact ((z.mul_left _).add_left n).trans (v.symm ▸ s)

variable {x U : ℕ}

theorem baja (t : 2≤x) (d : 2^10 ∣ iterar 16 x) :
    0 < iterar 26 x ∧ iterar 26 x < x := by
  obtain ⟨z,e⟩ := d
  have g := maximo x 16
  have p : 0 < iterar 16 x := CodexBAvocetasContraccion.positivo (by omega) _
  rw [e] at g p
  rw [show 26=16+10 by rfl,sumar,e,(ceros 10 z).1]
  omega

theorem mantiene (t : 2≤x) (d : 2^10 ∣ iterar 16 x) :
    Unica x 26 2 := by
  refine ⟨26,le_rfl,0,iterar 26 x,3^peso 26 x*3^2,fun q=>?_⟩
  have e : iterar 26 (x+modulo 26 2*q)=iterar 26 x+3^peso 26 x*3^2*q := by
    rw [modulo,mul_assoc,(alzar ..).1,mul_assoc]
  have z : 2^10 ∣ iterar 16 (x+modulo 26 2*q) := by
    rw [modulo,show (2:ℕ)^26=2^16*2^10 by decide,mul_assoc (2^16),mul_assoc (2^16),
      (alzar ..).1]
    exact dvd_add d (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  rw [←e]
  have h := baja (show 2≤x+modulo 26 2*q by omega) z
  exact ⟨h.1,h.2,rfl⟩

theorem fuerza (t : 2≤x) (U : ℕ) :
    ∃q<2^10,Unica (x+modulo 16 U*q) 26 2 := by
  obtain ⟨q,b,h⟩ := ajuste (iterar 16 x) (peso 16 x+U) 10
  refine ⟨q,b,mantiene (by omega) ?_⟩
  rwa [modulo,mul_assoc,(alzar ..).1,← mul_assoc,← pow_add]

end CodexBAvocetasDiezBitsParaUnaCaidaEnVeintiseis
#print axioms CodexBAvocetasDiezBitsParaUnaCaidaEnVeintiseis.ajuste
#print axioms CodexBAvocetasDiezBitsParaUnaCaidaEnVeintiseis.baja
#print axioms CodexBAvocetasDiezBitsParaUnaCaidaEnVeintiseis.mantiene
#print axioms CodexBAvocetasDiezBitsParaUnaCaidaEnVeintiseis.fuerza
