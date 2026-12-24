import CodexBAvocetasElCorteQueEligeEntreDiecinueveYVeintisiete

/- Codex B · R1966 · Avocetas. La primera fila con la excepción de seis es la décima desde cero. Cualquier ventana de 27 filas contiene una excepción y existen 26 filas consecutivas sin ella. -/
namespace CodexBAvocetasElPrimerRetornoASeisYTodasSusEsperas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (cuando unica)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma extiende)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (excluye ninguna)
open CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases (Centro fila lado)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos (inicial despues traslada recorta)
open CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres (origen Banda tabla cita demora perfil comun)
open CodexBAvocetasSoloUnaBandaParaLaReunionASeis (izquierda derecha intervalo necesita si_y_solo_si)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (orden)
open CodexBAvocetasDosRotacionesEnLaBandaDeSeis (retorno mueve salto corta distancia)
open CodexBAvocetasElCorteQueEligeEntreDiecinueveYVeintisiete (cambio diecinueve veintisiete proximo exacta)

theorem decide_diez (i : ℕ) : retorno i ↔
    1024*3^inferior i≤729*2^i ∧ 177147*2^i<262144*3^inferior i := by
  rw [retorno,Banda,escala,factor,div_le_div_iff₀ (by norm_num) (by positivity),
    div_lt_div_iff₀ (by positivity) (by norm_num),mul_comm _ (729:ℚ),mul_comm _ (177147:ℚ)]
  norm_cast

theorem arranca : retorno 10 ∧ cambio 10=27 := by
  have g : inferior 10=6 := by decide +kernel
  refine ⟨(decide_diez 10).mpr (by rw [g];decide),?_⟩
  norm_num [cambio,escala,factor,g]

theorem iniciales (v : i<10) : ¬retorno i := by
  have t : ∀k ∈ range 10,¬(1024*3^inferior k≤729*2^k ∧
      177147*2^k<262144*3^inferior k) := by decide +kernel
  exact fun z=>t i (mem_range.mpr v) ((decide_diez i).mp z)

theorem vuelve (m : ℕ) : ∃i,m≤ i ∧ i<m+27 ∧ retorno i := by
  induction m with
  | zero => exact ⟨10,by decide,by decide,arranca.1⟩
  | succ m ih =>
    obtain ⟨i,b,a,h⟩ := ih
    rcases b.eq_or_lt with rfl|r
    · obtain ⟨t,p,g,_⟩ := exacta h
      exact ⟨m+cambio m,by omega,by omega,g⟩
    exact ⟨i,by omega,by omega,h⟩

theorem hueco (v : 11≤ i) (p : i<37) : ¬retorno i := by
  have u := (exacta arranca.1).2.2.2 (i-10) (by omega) (by rw [arranca.2];omega)
  rwa [Nat.add_sub_of_le (by omega : 10≤ i)] at u

theorem techo (B : ℕ) : (∀m,∃i,m≤ i ∧ i<m+B ∧ retorno i) ↔ 27≤B := by
  refine ⟨fun p=>?_,fun h m=>?_⟩
  · obtain ⟨i,b,u,t⟩ := p 11
    by_contra! v
    exact hueco b (by omega) t
  obtain ⟨i,a,b,t⟩ := vuelve m
  exact ⟨i,a,by omega,t⟩

end CodexBAvocetasElPrimerRetornoASeisYTodasSusEsperas
#print axioms CodexBAvocetasElPrimerRetornoASeisYTodasSusEsperas.decide_diez
#print axioms CodexBAvocetasElPrimerRetornoASeisYTodasSusEsperas.arranca
#print axioms CodexBAvocetasElPrimerRetornoASeisYTodasSusEsperas.iniciales
#print axioms CodexBAvocetasElPrimerRetornoASeisYTodasSusEsperas.vuelve
#print axioms CodexBAvocetasElPrimerRetornoASeisYTodasSusEsperas.hueco
#print axioms CodexBAvocetasElPrimerRetornoASeisYTodasSusEsperas.techo
