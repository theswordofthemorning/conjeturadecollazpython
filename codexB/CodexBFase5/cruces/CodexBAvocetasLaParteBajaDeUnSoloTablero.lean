import CodexBAvocetasCadaRamaAltaTieneCompania

/- Codex B · R1171 · Avocetas. El éxito de R653 con largo uno en una altura garantiza que todos los positivos menores que el doble del tamaño llegan al uno, con un plazo explícito. -/
namespace CodexBAvocetasLaParteBajaDeUnSoloTablero
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel doble divide baja pisos resto)
variable {R : Regla}
open CodexBAvocetasElCosteDeUnaPreimagen (posible paso)
open CodexBAvocetasQuincePasosPosibles (Fila lista cabe toma)
variable {F₀ : Fila}
open CodexBAvocetasCopiarLasMascaras (banda par alcance primero lee)
open CodexBAvocetasDieciseisRondasParaLosRestos (aplica vuelta repite final)
open CodexBAvocetasLaPosicionDeCadaNumero (ancho lugar origen compara sube residuos avanza vuelve)
open CodexBAvocetasTresMarcasArrastranLaCuarta (Prueba Crece Tres Fiel marca ambas pareja)
variable {P : Prueba}
open CodexBAvocetasLaGarantiaDeUnaRonda (ronda)
open CodexBAvocetasSeDuplicaLaFranja (Tramo amplio)
open CodexBAvocetasLaInduccionPorAlturas (Pares tiempo duplica)
open CodexBAvocetasOchentaPasosParaLaBase (Final creciente pares inicial a_uno contacto)
open CodexBAvocetasCadaRamaAltaTieneCompania (Altas Una cambia estable hereda debilita transfiere)
open CodexBAvocetasCertificado (Cuatro Juntas izq der)
open CodexBAvocetasCopias (amplia)

theorem forma (d i p : ℕ) : numero 0 1 d i p=i+p*2^d := by
  simp only [numero,CodexBTodasLasClasesEnCadaLinea.linea,one_mul,zero_add]
  ring

theorem columna (l : k<3) (h : Juntas k q (numero 0 1 d i)) :
    Columna (Altas q) (2^d) i := by
  unfold Columna Altas
  interval_cases k
  · left
    simpa [izq,der,forma] using h.2
  · right
    have a : Cita q i (i+2*2^d) := by simpa [forma] using h.1
    have b : Cita q (i+2^d) (i+3*2^d) := by simpa [izq,der,forma] using h.2
    exact ⟨Or.inl (cambia a),Or.inr (cambia b)⟩
  right
  have a : Cita q i (i+3*2^d) := by simpa [forma] using h.1
  have b : Cita q (i+2^d) (i+2*2^d) := by simpa [izq,der,forma] using h.2
  exact ⟨Or.inr (cambia b),Or.inl (cambia a)⟩

theorem del_tablero (h : tablero 0 1 0 d q=true) : Nivel (Altas q) (2^d) := by
  intro i p l
  obtain ⟨j,r,k,c,m⟩ := (exacto ..).mp h i p (by omega)
  rw [show i+j=i by omega] at m
  exact columna c m

theorem cero (h : Cita 0 x y) : x=y := by
  obtain ⟨i,p,j,q,z⟩ := h
  rw [show i=0 by omega,show j=0 by omega] at z
  simpa only [iterar] using z

theorem todo (h : Nivel (Altas q) (2^d)) : Tramo Final (2^(d+1)) (tiempo d q 80) := by
  rcases Nat.eq_zero_or_pos q with r|r
  · subst q
    by_cases v : d=0
    · subst d
      rw [tiempo,show 0-7=0 by decide,zero_mul,add_zero]
      exact fun i p l=>inicial i p (by omega)
    have s : 1<2^d := Nat.one_lt_two_pow (by omega)
    rcases h 1 (by decide) s with l|⟨l,_⟩
    · have := cero l
      omega
    rcases l with b|b <;> have := cero b <;> omega
  exact transfiere h r

theorem llegada (h : tablero 0 1 0 d q=true) (p : 0<n) (v : n<2^(d+1)) :
    ∃j≤81+16*(d-7)*q, iterar j n=1 := by
  rw [show 81+16*(d-7)*q=tiempo d q 80+1 by unfold tiempo;ring]
  exact a_uno (todo (del_tablero h) _ p v)

end CodexBAvocetasLaParteBajaDeUnSoloTablero
#print axioms CodexBAvocetasLaParteBajaDeUnSoloTablero.forma
#print axioms CodexBAvocetasLaParteBajaDeUnSoloTablero.columna
#print axioms CodexBAvocetasLaParteBajaDeUnSoloTablero.del_tablero
#print axioms CodexBAvocetasLaParteBajaDeUnSoloTablero.cero
#print axioms CodexBAvocetasLaParteBajaDeUnSoloTablero.todo
#print axioms CodexBAvocetasLaParteBajaDeUnSoloTablero.llegada
