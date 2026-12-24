import CodexBAvocetasLasReunionesDeUnRestoConErrores

/- Codex B · R1000 · Avocetas. Crecen juntos el prefijo y la tolerancia. Con P potencia de tres y altura 5 por P más 5j basta un resto y se admiten K por 3 elevado a 4j columnas fallidas. El umbral contrario es uniforme en j y en el resto. -/
namespace CodexBAvocetasMenosColumnasConErrores
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad seis)
open CodexBAvocetasUnaExcepcionFijaDePrueba (salida)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBVentanaTernaria (largo periodo potencia recorta)
open CodexBAvocetasLosVerticesDelArbol (Vertices)
open CodexBAvocetasElPlazoDeLaProgresion (fuerza destino)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasUnTestEnUnSoloResto (prueba lee reduce)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (LlegaA1 Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d e r i j k l m n B D w s t q P : ℕ} {f g : Fila}
open CodexBAvocetasLaUnidadEnElRestoElegido (Codigo factor existe valor)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasUnIntervaloDesdeUnResiduo (bajo unidad representa intervalo)
open CodexBAvocetasElAmarreHastaVeinteVecesD (veinte)
open CodexBAvocetasUnTestEnUnSoloResto (pasa)
open CodexBAvocetasLasColumnasDeUnSoloResto (columna cabe)
open CodexBAvocetasCuantasColumnasTieneUnResto (orden coloca)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasUnaVueltaEnLosRestosUno (ajenos ajeno)
open CodexBAvocetasLasComparacionesRotas (rotas rota)
open CodexBAvocetasElRastroDeUnFallo (Toca origen)
open Finset
open CodexBAvocetasDeUnCambioALaLista (cota sigue toca)
open CodexBAvocetasLaEscalaDeLaColumnaRota (Huella unica quita localiza)
open CodexBAvocetasSoloFallosDelMismoResto (lista malas miembro sitia)
open CodexBAvocetasDieciochoPorElModulo (cota_lista)
open CodexBAvocetasLaRespuestaMinoritaria (otros minoria)
open CodexBAvocetasAmbosBitsExigenMuchasColumnas (difiere ambas)
variable {K H : ℕ}
open CodexBAvocetasLaCotaUniformeEnElPrefijo (uniforme fijo cuatro)
open CodexBAvocetasUnaCadenaEnCadaAltura (excluye)
open CodexBAvocetasCertificado (lectura)
open CodexBAvocetasCualquierPrefijoTernario (fija)
variable {R : ℕ → ℕ → ℕ → Bool}
open CodexBAvocetasLasReunionesDeUnRestoConErrores (faltan contiene menos cero)
def tramo (l j : ℕ) := 5*(3^l+j)-l

theorem escala (l : ℕ) : 5*l≤4*3^l := by
  induction l with
  | zero => decide
  | succ l ih =>
    have p : 0<3^l := by positivity
    rw [pow_succ]
    omega

theorem altura (l j : ℕ) : l+tramo l j=5*(3^l+j) := by
  have := escala l
  unfold tramo
  omega

theorem cota (l j K : ℕ) :
    (3^l*(K*3^(4*j)))^5≤K^5*(3^(3^l+5*j))^4 := by
  rw [mul_left_comm,mul_pow,←pow_add,←pow_mul,←pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by have := escala l;omega))

theorem todos (h : ¬Collatz) (K : ℕ) :
    ∃ H, ∀ l>H, ∀ j a, a%3≠0 → ∀ q, K*3^(4*j)<(faltan pareja a l (tramo l j) q).card := by
  obtain ⟨H,r⟩ := uniforme h K
  refine ⟨H,?_⟩
  intro l v j a p q
  have b := Nat.lt_pow_self (by decide : 1<3) (n:=l)
  have g : 0<l := by omega
  have t := r (3^l+5*j) (by omega) l g (by omega) a p _ (cuatro l)
  rw [show 3^l+5*j+4*3^l-l=tramo l j by unfold tramo;omega] at t
  by_contra! m
  have d := (card_le_card (contiene (conserva 1) g p (tramo l j) q)).trans m
  exact t.not_ge ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ d) 5).trans (cota l j K))

def Admite (R : ℕ → ℕ → ℕ → Bool) (K : ℕ) :=
  ∀ H, ∃ l>H, ∃ j, ∃ a<3^l, a%3≠0 ∧ ∃ q, (faltan R a l (tramo l j) q).card≤K*3^(4*j)

theorem equivalente (K : ℕ) :
    (Collatz ↔ Admite dos K) ∧ (Collatz ↔ Admite pareja K) := by
  have h : Collatz → Admite dos K := by
    intro g H
    let l := H+1
    have v : 0<l := by unfold l;omega
    obtain ⟨q,r⟩ := (veinte (l+tramo l l)).mpr (fun x p _=>g x p)
    have s := pasa v (by decide : 1%3≠0) r
    exact ⟨l,by unfold l;omega,l,1,one_lt_pow₀ (by decide) v.ne',by decide,q,
      by rw [cero s];omega⟩
  have d : Admite dos K → Admite pareja K := by
    intro t H
    obtain ⟨l,b,j,a,c,e,q,r⟩ := t H
    exact ⟨l,b,j,a,c,e,q,(menos ..).trans r⟩
  have y : Admite pareja K → Collatz := by
    intro t
    by_contra g
    obtain ⟨H,r⟩ := todos g K
    obtain ⟨l,b,j,a,_,e,q,x⟩ := t H
    exact (r l b j a e q).not_ge x
  exact ⟨⟨h,fun t=>y (d t)⟩,⟨fun t=>d (h t),y⟩⟩

end CodexBAvocetasMenosColumnasConErrores
#print axioms CodexBAvocetasMenosColumnasConErrores.escala
#print axioms CodexBAvocetasMenosColumnasConErrores.altura
#print axioms CodexBAvocetasMenosColumnasConErrores.cota
#print axioms CodexBAvocetasMenosColumnasConErrores.todos
#print axioms CodexBAvocetasMenosColumnasConErrores.equivalente
