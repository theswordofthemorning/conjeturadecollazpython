import CodexBUnBitParaElCuadrado

/- Codex B · R334. Desde la lista de cifras y un bit del reloj total se recuperan todos los tipos locales. Se usa el mismo bit para cada posición. -/
namespace CodexBUnBitPorRama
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z n k i j w H r L P : ℕ}
set_option maxHeartbeats 2450000

noncomputable def texto (x i : ℕ) := cifra (U^[i] x)
def atras (a t : ℕ) := if a=3 then 1-t else if a=2 then 1 else 0

def cargo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => vale (f 0)+cargo (fun i=>f (i+1)) k

def leeTipo (f : ℕ → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | k+1 => atras (f 0) (leeTipo (fun i=>f (i+1)) t k)

def marca (f : ℕ → ℕ) (b n i : ℕ) :=
  leeTipo (fun j=>f (i+j)) ((cargo f n+b)%2) (n-i)

theorem retrocede (p : Sitio x) : atras (cifra x) (tipo8 (U x))=tipo8 x := by
  obtain ⟨f,k,rfl⟩ := (show ∃ f k, x = inicio f k from ⟨_,_,origen p⟩)
  rw [cifra,tipo8,(CodexBOchoFilas.avanza f k).1,tipo8,(CodexBOchoFilas.modulos f k).1,
    ←de_sitio (concreta f k).2.2,(concreta f k).2.1]
  cases f <;> decide

theorem sigue (x : ℕ) : (fun j=>texto x (j+1))=texto (U x) := by
  funext j
  rw [texto,texto,Function.iterate_succ_apply]

theorem suma_cifras (x n : ℕ) : cargo (texto x) n=precio x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [cargo,sigue,ih,precio];rfl

theorem decodifica (p : Sitio x) (n : ℕ) :
    leeTipo (texto x) (tipo8 (U^[n] x)) n=tipo8 x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [leeTipo,sigue,Function.iterate_succ_apply,ih (sitio p)]
    exact retrocede p

theorem recupera_todos (p : Sitio x) (l : i≤n) :
    marca (texto x) (bit x n) n i=tipo8 (U^[i] x) := by
  have h : (cargo (texto x) n+bit x n)%2=tipo8 (U^[n] x) := by
    have t := resto p n
    rw [suma_cifras,bit]
    have d : tipo8 (U^[n] x)≤1 := by unfold tipo8;split <;> omega
    omega
  have e : (fun j=>texto x (i+j))=texto (U^[i] x) := by
    funext j
    rw [texto,add_comm,Function.iterate_add_apply,texto]
  rw [marca,h,e]
  have t := decodifica (mantiene p i) (n-i)
  rwa [←Function.iterate_add_apply,Nat.sub_add_cancel l] at t

def Coincide (f g : ℕ → ℕ) (b c n k i j : ℕ) :=
  (∀ h<k, f (i+h)=g (j+h)) ∧ marca f b (n+k) (i+k)=marca g c (n+k) (j+k)

theorem compara_mapa (p : Sitio x) (q : Sitio y) (l : x<2^w) (r : y<2^w)
    (a : i≤n) (b : j≤n) (s : Basta w n k) :
    Coincide (texto x) (texto y) (bit x (n+k)) (bit y (n+k)) n k i j ↔
    U^[i] x=U^[j] y := by
  have t : (∀ h<k, texto x (i+h)=texto y (j+h)) ↔ Igual (U^[i] x) (U^[j] y) k := by
    unfold texto Igual
    simp only [←Function.iterate_add_apply,add_comm i,add_comm j]
  rw [Coincide,t,recupera_todos p (by omega),recupera_todos q (by omega),
    ←triangula p q l r a b s]
  have v := mantiene p (i+k)
  have u := mantiene q (j+k)
  unfold Sitio at u v
  apply and_congr_right
  intro _
  unfold tipo8
  grind

end CodexBUnBitPorRama
#print axioms CodexBUnBitPorRama.retrocede
#print axioms CodexBUnBitPorRama.sigue
#print axioms CodexBUnBitPorRama.suma_cifras
#print axioms CodexBUnBitPorRama.decodifica
#print axioms CodexBUnBitPorRama.recupera_todos
#print axioms CodexBUnBitPorRama.compara_mapa
