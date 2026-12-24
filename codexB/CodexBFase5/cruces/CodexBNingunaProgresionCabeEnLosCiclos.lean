import CodexBTodoCicloDejaUnOcho

/- Codex B · R484. El número de puntos periódicos en un intervalo admite una cota uniforme en la altura. Ninguna progresión aritmética infinita puede consistir en tales puntos. -/
namespace CodexBNingunaProgresionCabeEnLosCiclos
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta)
open CodexBUnaUveMenosQueSemillas (Viajeros uves simetria)
open CodexBElPrecioDeUnCicloDesconocido (Periodico invierte)
open CodexBNingunaPrimeraUveEsPeriodica (adelante previo libre ninguno)
open CodexBSoloElCicloPuedeFingirUnaUve (candidatos salidas vueltas diagnostico)
open CodexBLasUvesQueYaExistenEnLaVentana (vistas tiempo)
open CodexBLasSalidasSonLaCapaNueva (puntos Alcance antes inclusion suma capa fecha)
open CodexBCopiaSimultanea (D Q A alza cabecera)
open CodexBCincoFechasDeAjuste (prolonga)
open CodexBElMaximoEnUnaSolaProgresion (serie fila)
open CodexBVentanaTernaria (largo)
open CodexBUnImparEnFechaFija (Ajuste recorre)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBAUnaHoraTodosLosDestinos (Banda espera hora prepara todos siguiente unidad viaja rango)
open CodexBContarAristasEnLugarDeParejas (es_bifurca)
open CodexBDeCadaAristaASuOrigen (pasos sale)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas Sitio Dentro impar pares terna fuerza viajan)
open CodexBElMapaUniversalDeUnaSubfamilia (Pareja Visible dentro sincrona realiza)
open CodexBTodasLasPrimerasUvesDeUnaSubfamilia (Uve Leida lee sincrona_primera)
open CodexBTodoCicloDejaUnOcho (Pico SinOtros Acotados mayor)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


open CodexBUnaCajaEnCualquierAltura (Caja)

theorem cota (g : Caja a m n S) (p : ∀ x∈S, Periodico x) : #S≤3*29^n*(m+1) := by
  have h : Set.InjOn (iterar (5*n)) ↑S :=
    fun x t y l e=>invierte (p x t) (p y l) e
  rw [←card_image_of_injOn h]
  exact CodexBCuantosDestinosEnCincoN.recta g

theorem margen (v : 3*(m+1)<10^q) (u : 24*(L+q)≤n) :
    10^L*(3*29^n*(m+1))<32^n := by
  calc
    _ = (10^L*(3*(m+1)))*29^n := by ring
    _ < (10^L*10^q)*29^n := by gcongr
    _ ≤ _ := by rw [←pow_add]; exact CodexBNuevesCota.letras _ _ u

def fila (a m n : ℕ) := (range (32^n)).image fun i=>a+m*i

theorem longitud (p : 0<m) (a n : ℕ) : #(fila a m n)=32^n := by
  have f : Function.Injective (fun i=>a+m*i) :=
    fun _ _ t=>Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel t)
  rw [fila,card_image_of_injective _ f,card_range]

theorem cubo (p : 0<m) (a n : ℕ) : Caja a m n (fila a m n) := by
  intro x v
  obtain ⟨i,t,rfl⟩ := mem_image.mp v
  have r := Nat.mul_lt_mul_of_pos_left (mem_range.mp t) p
  rw [mul_comm (32^n)]
  omega

theorem precision (p : 0<m) (a : ℕ) (v : 3*(m+1)<10^q) (u : 24*(L+q)≤n)
    (h : S⊆fila a m n) (e : ∀ x∈S, Periodico x) :
    10^L*#S<32^n :=
  (Nat.mul_le_mul_left _ (cota (a:=a) (fun _ t=>cubo p a n _ (h t)) e)).trans_lt (margen v u)

theorem hueco (p : 0<m) (a : ℕ) (v : 3*(m+1)<10^q) (u : 24*q≤n) :
    ∃ i<32^n, ¬Periodico (a+m*i) := by
  by_contra! f
  have h : ∀ x∈fila a m n, Periodico x := by
    intro x t
    obtain ⟨i,r,rfl⟩ := mem_image.mp t
    exact f i (mem_range.mp r)
  have e := precision p a v (by omega : 24*(0+q)≤n) Subset.rfl h
  rw [longitud p,pow_zero,one_mul] at e
  exact (lt_irrefl _) e

theorem nunca (p : 0<m) (a : ℕ) : ∃ i, ¬Periodico (a+m*i) := by
  obtain ⟨i,_,t⟩ := hueco p a (Nat.lt_pow_self (by decide : 1<10)) (le_refl _)
  exact ⟨i,t⟩

end CodexBNingunaProgresionCabeEnLosCiclos
#print axioms CodexBNingunaProgresionCabeEnLosCiclos.cota
#print axioms CodexBNingunaProgresionCabeEnLosCiclos.margen
#print axioms CodexBNingunaProgresionCabeEnLosCiclos.longitud
#print axioms CodexBNingunaProgresionCabeEnLosCiclos.cubo
#print axioms CodexBNingunaProgresionCabeEnLosCiclos.precision
#print axioms CodexBNingunaProgresionCabeEnLosCiclos.hueco
#print axioms CodexBNingunaProgresionCabeEnLosCiclos.nunca
