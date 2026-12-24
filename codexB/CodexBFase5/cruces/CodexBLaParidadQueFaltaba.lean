import CodexBCuatroCifrasYElExtremo

/- Codex B · R329. El reloj clásico equivale al tiempo del atajo más los impares. La suma local de las cifras y un bit de tipo dan su resto módulo cuatro. -/
namespace CodexBLaParidadQueFaltaba
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBOchoFilas (origen concreta impares)
open CodexBPalabrasDeCincoLetras (pasos avanza)
open CodexBUltimoTipoSuficiente (Filas exacta relojes)
open Salidas (iterar sumar T)
open Reinicios (peso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y a n i j k r L P : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

def tipo8 (x : ℕ) := if x%9=8 then 1 else 0
def vale (a : ℕ) := if a=0 then 3 else if a=1 then 5 else if a=2 then 2 else 1
def esB (x : ℕ) := if cifra x=3 ∧ x%9=2 then 1 else 0

noncomputable def precio (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => vale (cifra x)+precio (U x) k

noncomputable def vecesB (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => esB x+vecesB (U x) k

noncomputable def clasico (x n : ℕ) := tiempo x n+cuenta x n
noncomputable def bit (x n : ℕ) := (clasico x n+tipo8 x)%2

theorem una (p : Sitio x) :
    largo x+impares x+tipo8 (U x)=vale (cifra x)+tipo8 x+4*esB x := by
  obtain ⟨f,k,rfl⟩ := (show ∃ f k, x = inicio f k from ⟨_,_,origen p⟩)
  rw [largo,impares,esB,cifra,(concreta f k).1,(concreta f k).2.1,
    (CodexBOchoFilas.avanza f k).1]
  unfold tipo8
  rw [(CodexBOchoFilas.modulos f k).1,←CodexBCincoLetras.de_sitio (concreta f k).2.2,(concreta f k).2.1]
  cases f <;> decide

theorem cuenta_entera (p : Sitio x) (n : ℕ) :
    clasico x n+tipo8 (U^[n] x)=precio x n+tipo8 x+4*vecesB x n := by
  induction n generalizing x with
  | zero => simp [clasico,cuenta,tiempo,peso,precio,vecesB]
  | succ n ih =>
    have v := ih (sitio p)
    have t := una p
    unfold clasico at *
    rw [tiempo,pasos p,precio,vecesB,Function.iterate_succ_apply]
    omega

theorem resto (p : Sitio x) (n : ℕ) :
    (clasico x n+tipo8 (U^[n] x))%4=(precio x n+tipo8 x)%4 := by
  rw [cuenta_entera p n,Nat.add_mul_mod_self_left]

theorem peso_cifras (h : Igual x y n) : precio x n=precio y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have v : cifra x=cifra y := h 0 (by omega)
    rw [precio,precio,v,ih (x:=U x) (y:=U y) (fun i l=>by simpa only [Function.iterate_succ_apply] using h (i+1) (by omega))]

theorem recupera (p : Sitio x) (q : Sitio y) (h : Igual x y n) :
    bit x n=bit y n ↔ U^[n] x%9=U^[n] y%9 := by
  have u := resto p n
  have v := resto q n
  rw [peso_cifras h] at u
  have r := mantiene p n
  have s := mantiene q n
  unfold Sitio at r s
  unfold bit
  unfold tipo8 at u v ⊢
  split_ifs at * <;> omega

theorem filas (p : Sitio x) (q : Sitio y) :
    Filas x y n ↔ Igual x y n ∧ bit x n=bit y n := by
  rw [compara p q]
  exact and_congr_right (fun h=>(recupera p q h).symm)

theorem congruencia (p : Sitio x) (q : Sitio y) :
    x ≡ y [MOD 9*2^tiempo x n] ↔ Igual x y n ∧ bit x n=bit y n :=
  (exacta p q).symm.trans (filas p q)

end CodexBLaParidadQueFaltaba
#print axioms CodexBLaParidadQueFaltaba.una
#print axioms CodexBLaParidadQueFaltaba.cuenta_entera
#print axioms CodexBLaParidadQueFaltaba.resto
#print axioms CodexBLaParidadQueFaltaba.peso_cifras
#print axioms CodexBLaParidadQueFaltaba.recupera
#print axioms CodexBLaParidadQueFaltaba.filas
#print axioms CodexBLaParidadQueFaltaba.congruencia
