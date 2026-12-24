import CodexBLaTablaCompletaDeDirecciones

/- Codex B · R552. Para el recorrido que usa la entrada inmediatamente anterior, cada trito cuesta uno, dos o cuatro pasos y el bit final añade cero o uno al primer paso. -/
namespace CodexBElCosteDeUnTritoEsUnoDosOCuatro
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBAgregarUnCeroTrasElPrimerUno (Falla Marca Primera Paso)
open CodexBUnaSolaExcepcionEnElCorte (Cubierto)
open CodexBTodoViajeroTocaLaUltimaTerceraParte (cabecera punto frente pertenece en_frente extremo contiene crece sube cubre)
open CodexBElFrenteConservaCadaClase (representa cubierto)
open CodexBElDestinoAltoRecuerdaAlBajo (nivel escala bajo escribe limite nivel_punto base pareja comprime)
open CodexBLosPisosDelFrenteTernario (celda piso tabla posiciones ubica forma altura pertenece_tabla tamano)
open CodexBElFrenteAgotaLosPisos (sitio ubica_punto piso_de hasta aparece agota)
open CodexBDosMandosParaElFrente (boton gira sube_piso botones creacion ambas)
open CodexBReglasDeLaVueltaYElAscenso (formulas mismo arriba divide unico)
open CodexBVentanaTernaria (largo periodo recorta)
open CodexBUnaSolaVueltaPorPiso (en_piso vueltas recorre cierra)
open CodexBEncuentroDieciseis (viajero)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBTodasLasPrimerasUvesDeUnaSubfamilia (Uve)
open CodexBElPrecioDeUnCicloDesconocido (Periodico)
open CodexBCadaAscensoEsCandidatoAUve (resto candidata mod_nueve siguiente)
open CodexBCadaCandidataTieneOrigenUnico (centro normal pertenece_centro mismo_centro destino entrada)
open CodexBDosOCuatroPosicionesPorEntrada (ancho hijo desfase posicion arranca sigue nueve lee candidato)
open CodexBElOrigenDeCadaPosicion (ancla origen entra recupera unico_origen biyeccion)
open CodexBElPrecioDeLaDireccionEnElFrente (precio fecha cotas completa)
open CodexBUnTritoPorPisoYUnBitFinal (posicionT salto tipo tipo_bit unidad_bit legal paridad hijos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def coste : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => coste k (n/3)+2^(n%3)

theorem letra (n : ℕ) : tipo n+1+salto n=2^(n%3) := by
  unfold tipo salto
  have h : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases h with h|h|h <;> rw [h] <;> decide

theorem total (k n : ℕ) (v : b<2) :
    precio (k+1) (posicionT k n b)=1+coste k n+b := by
  induction k generalizing n b with
  | zero =>
    rw [posicionT,CodexBElPrecioDeLaDireccionEnElFrente.formula
      (by simp [piso] : 2∈piso 0) (show b<ancho 2 from v),precio,coste]
  | succ k ih =>
    rw [posicionT,CodexBElPrecioDeLaDireccionEnElFrente.formula
      (CodexBUnTritoPorPisoYUnBitFinal.forma k (n/3) (tipo_bit n)).1 (hijos k n v),
      ih _ (tipo_bit n),coste,←letra n]
    omega

theorem alcanza (k n : ℕ) (v : b<2) :
    posicionT k n b∈frente (1+coste k n+b) := by
  rw [←total k n v]
  exact fecha (CodexBUnTritoPorPisoYUnBitFinal.forma k n v).1

theorem ceros (k : ℕ) : coste k 0=k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [coste,show 0/3=0 by decide,ih];rfl

theorem doses (k : ℕ) : coste k (3^k-1)=4*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 0<3^k := by positivity
    rw [coste,pow_succ,show (3^k*3-1)/3=3^k-1 by omega,ih,show (3^k*3-1)%3=2 by omega]
    omega

theorem bordes (k : ℕ) :
    precio (k+1) (posicionT k 0 0)=k+1 ∧
    precio (k+1) (posicionT k (3^k-1) 1)=4*k+2 := by
  rw [total _ _ (by decide : 0<2),total _ _ (by decide : 1<2),ceros,doses]
  omega

theorem lectura : Collatz ↔ ∀ k, ∀ n<3^k, ∀ b<2, LlegaA1 (posicionT k n b) := by
  constructor
  · intro g k n _ b v
    have t := (forma (CodexBUnTritoPorPisoYUnBitFinal.forma k n v).1).1
    exact g _ (lt_of_lt_of_le (by positivity) t)
  intro f
  apply CodexBElFrenteAgotaLosPisos.decision.mpr
  intro w y u
  cases w with
  | zero =>
    simp only [piso,mem_singleton] at u
    subst y
    exact CodexBElMenorYLasDosCabeceras.pequeno (by decide) (by decide)
  | succ k =>
    rw [←CodexBLaTablaCompletaDeDirecciones.imagen] at u
    obtain ⟨⟨n,b⟩,h,rfl⟩ := mem_image.mp u
    exact f k n (mem_range.mp (mem_product.mp h).1) b (mem_range.mp (mem_product.mp h).2)

end CodexBElCosteDeUnTritoEsUnoDosOCuatro
#print axioms CodexBElCosteDeUnTritoEsUnoDosOCuatro.letra
#print axioms CodexBElCosteDeUnTritoEsUnoDosOCuatro.total
#print axioms CodexBElCosteDeUnTritoEsUnoDosOCuatro.alcanza
#print axioms CodexBElCosteDeUnTritoEsUnoDosOCuatro.ceros
#print axioms CodexBElCosteDeUnTritoEsUnoDosOCuatro.doses
#print axioms CodexBElCosteDeUnTritoEsUnoDosOCuatro.bordes
#print axioms CodexBElCosteDeUnTritoEsUnoDosOCuatro.lectura
