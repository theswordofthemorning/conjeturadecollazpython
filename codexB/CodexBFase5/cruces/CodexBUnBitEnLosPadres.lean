import CodexBUnBitPorRama

/- Codex B · R335. En los 6800 padres se usa sólo la paridad del tiempo clásico. Se descuenta el prefijo ya fijado de cada subfamilia. -/
namespace CodexBUnBitEnLosPadres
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
open CodexBLaParidadQueFaltaba (bit tipo8 clasico congruencia recupera)
open CodexBCincoLetras (de_sitio)
open CodexBElPrimerSitioDeTiempoMinimo (minimo coef cumple primero)
open CodexBElUmbralDeUnBit (VeTodo techo altura exacto separa limites)
open CodexBAlturaSegunLasCifras (libre)
open CodexBCuantasCifrasPuedenSubir (cota)
open CodexBUnBitParaElCuadrado (Basta triangula siempre lineal)
open CodexBLaParidadQueFaltaba (precio vale resto)
open CodexBUnBitPorRama (Coincide texto compara_mapa)
open CodexBEncuentroDieciseis (viajero)
open CodexBRetornoDeLetras (comun dos)
open CodexBComparaDosSitios (quita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b c h x y z n k i j w H r L P : ℕ}
set_option maxHeartbeats 1750000

noncomputable def entrada (x : ℕ) := iterar 2 x
noncomputable def ancho (x k : ℕ) := tiempo (entrada x) k+2
def Mismo (x y k : ℕ) := Igual (entrada x) (entrada y) k ∧
    clasico (entrada x) k%2=clasico (entrada y) k%2

theorem par (p : viajero x) (k : ℕ) :
    bit (entrada x) k=(clasico (entrada x) k+1)%2 := by
  rw [bit,tipo8,entrada,ite_eq_left (dos p).2.1]

theorem resuelve (p : viajero x) (q : viajero y) :
    Mismo x y k ↔ x ≡ y [MOD 2^ancho x k] := by
  have b : clasico (entrada x) k%2=clasico (entrada y) k%2 ↔
      bit (entrada x) k=bit (entrada y) k := by rw [par p,par q];omega
  have a : Sitio (entrada x) := (comun p).1
  have t : Sitio (entrada y) := (comun q).1
  rw [Mismo,b,←congruencia a t,ancho,pow_add,show (2:ℕ)^2=4 by decide]
  have f : 4*(9*2^tiempo (entrada x) k)=9*(2^tiempo (entrada x) k*4) := by ring
  constructor
  · intro e
    have z := e.mul_left' 4
    rw [f,entrada,entrada,(dos p).1,(dos q).1] at z
    exact Nat.ModEq.mul_left_cancel' (by decide : 9≠0) (Nat.ModEq.add_right_cancel' _ z)
  intro e
  have z := (e.mul_left' 9).add_right 5
  rw [←f,←(dos p).1,←(dos q).1] at z
  exact Nat.ModEq.mul_left_cancel' (by decide : 4≠0) z

theorem precio (p : viajero x) (q : viajero y) (l : x<2^w) (r : y<2^w)
    (t : w≤k+2) (g : Mismo x y k) : x=y := by
  have a := (cotas (entrada x) k).1
  have b : 2^w≤2^ancho x k := Nat.pow_le_pow_right (by decide) (by unfold ancho;omega)
  exact ((resuelve p q).mp g).eq_of_lt_of_lt (l.trans_le b) (r.trans_le b)

theorem quita_potencia (d : Nat.Coprime b 2) :
    a+2^n*(b*x) ≡ a+2^n*(b*y) [MOD 2^L] ↔ x ≡ y [MOD 2^(L-n)] := by
  by_cases z : n≤L
  · have h := quita (m:=x) (n:=y) (r:=a) (Nat.two_pow_pos n) (d.pow_right (L-n))
    rwa [←pow_add,Nat.add_sub_of_le z] at h
  rw [show L-n=0 by omega,pow_zero]
  exact ⟨fun _=>by unfold Nat.ModEq;omega,fun _=>((show
    a+2^n*(b*x) ≡ a+2^n*(b*y) [MOD 2^n] by unfold Nat.ModEq;simp).of_dvd
      (pow_dvd_pow _ (by omega)))⟩

def indice (a b h t : ℕ) := a+589824*(2^b*3^h*t)

theorem sigue_en (p : viajero a) (b h t : ℕ) : viajero (indice a b h t) := by
  unfold indice viajero;rw [Nat.add_mul_mod_self_left];exact p

theorem subfamilia (p : viajero a) :
    Mismo (indice a b h x) (indice a b h y) k ↔
     x ≡ y [MOD 2^(tiempo (entrada (indice a b h x)) k-(14+b))] := by
  rw [resuelve (sigue_en p _ _ _) (sigue_en p _ _ _),ancho]
  have e (t : ℕ) : indice a b h t=a+2^(16+b)*(9*3^h*t) := by
    rw [indice,pow_add];ring
  have d := quita_potencia (a:=a) (x:=x) (y:=y) (n:=16+b)
    (L:=tiempo (entrada (indice a b h x)) k+2)
    (Nat.Coprime.mul_left (by decide : Nat.Coprime 9 2)
      ((by decide : Nat.Coprime 3 2).pow_left h))
  rw [←e,←e,show tiempo (entrada (indice a b h x)) k+2-(16+b)=
    tiempo (entrada (indice a b h x)) k-(14+b) by omega] at d
  exact d

end CodexBUnBitEnLosPadres
#print axioms CodexBUnBitEnLosPadres.par
#print axioms CodexBUnBitEnLosPadres.resuelve
#print axioms CodexBUnBitEnLosPadres.precio
#print axioms CodexBUnBitEnLosPadres.quita_potencia
#print axioms CodexBUnBitEnLosPadres.sigue_en
#print axioms CodexBUnBitEnLosPadres.subfamilia
