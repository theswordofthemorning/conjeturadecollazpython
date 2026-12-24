import CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa

/- Codex B · R1921 · Avocetas. Frente a la guía, todo sufijo propio del primer rival tiene a lo sumo el peso del sufijo correspondiente. Al quitar el primer paso quedan pesos finales iguales. -/
namespace CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (SinAtajo ConAtajo alternativas)
open CodexBAvocetasTodaLaGuiaOUnSoloAtajo (libre toda_copia)
open CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord (congela)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla paridad avance ultimo tramo valor cero uno siguiente orden)
open CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto (Supera separar obliga a_tiempo)
open CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor (BajoTres otra gana recorta esencial)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa bit)
open CodexBAvocetasElRitmoDeLasSegundasClases (no_juntas)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa fase_mayor)
open CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno (peso_temprano)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj)
open CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias (al_menos)
open CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj (igualdad)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (distancia)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla suficiente)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma)
open CodexBAvocetasLaGuiaNoNecesitaUnBordeParaExcluirAlRival (copia sin_reunion total sin_tope)
open CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa (cuenta resto respira inversas franja)

theorem primero (m : Inicial n d (L+1) x) : x%2=1 ∧ T x%3=2 := by
  have a := CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj.firme m 1 (by omega)
  rw [peso,peso] at a
  have p : x%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one x with q|q
    · simp [q] at a
    exact q
  exact ⟨p,by rw [T];split <;> omega⟩

theorem menores (h : Ras d n) (m : Inicial n d k x) (l : k≤d)
    (p : i<k) : tramo k i x≤tramo d i n := by
  by_contra! t
  exact m.2 i p ⟨ultimo k i x,by rw [ultimo,←sumar,Nat.sub_add_cancel p.le,m.1.1],
    Or.inl (otra (esencial h) (by omega) t)⟩

theorem cola (i L d n : ℕ) (v : i≤L) :
    tramo (d+L) i n=tramo L i (iterar d n) := by
  rw [tramo,tramo,ultimo,ultimo,←sumar,show d+L-i=d+(L-i) by omega]

theorem conserva (h : Ras (s+1+L) n) (m : Inicial n (s+1+L) (L+1) x) (t : 0<s) :
    peso L (iterar (s+1) n)=peso L (T x) := by
  obtain ⟨a,b⟩ := cuenta m t
  have u : minimo (s+1)=minimo s := (reloj t).mp a
  rw [peso,(primero m).1,suma,h _ (by omega : s+1≤s+1+L)] at b
  omega

theorem restante (h : Ras (s+1+L) n) (m : Inicial n (s+1+L) (L+1) x) (t : 0<s) :
    Paralela L (iterar (s+1) n) (T x) := by
  have e := m.1.1
  rw [iterar,sumar] at e
  have u := conserva h m t
  refine ⟨e.symm,u,fun i l=>?_⟩
  have p := menores h m (by omega) (by omega : L-i<L+1)
  rw [show L+1=1+L by omega,cola _ L 1 _ (by omega),iterar,iterar,
    cola _ L (s+1) _ (by omega)] at p
  have a := separar (n:=iterar (s+1) n) (Nat.sub_le L i)
  have b := separar (n:=T x) (Nat.sub_le L i)
  rw [Nat.sub_sub_self l] at a b
  omega

end CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar
#print axioms CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar.primero
#print axioms CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar.menores
#print axioms CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar.cola
#print axioms CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar.conserva
#print axioms CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar.restante
