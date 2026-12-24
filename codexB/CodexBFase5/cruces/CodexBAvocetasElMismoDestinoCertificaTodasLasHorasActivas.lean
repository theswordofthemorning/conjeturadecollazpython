import CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva

/- Codex B · R1864 · Avocetas. Un destino sin rival y una rama inversa por cada hora activa bastan para estrenar todas las horas activas al variar sólo el trito correspondiente. -/
namespace CodexBAvocetasElMismoDestinoCertificaTodasLasHorasActivas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Gana Mejor)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero)
open CodexBAvocetasUnSoloPesoParaElRivalMasRapido (cotas)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasSoloCuentanLosTritosDelRetraso (tritos mon)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (paso fecha)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios (cabe)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa iguala)
open CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva (tarde)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo ultima le_ultima activa_ultima exacta)
open CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible (vuelta misma_fecha)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasElPrimerRivalDelPropioDestino (positiva estricta menor relacion real_cero)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base alterna abre entra trito)

theorem anterior (p : minimo (i+1)=b+1) : tritos i≤b := by
  have a := piso (i+1)
  rw [p,pow_succ 2] at a
  have z := (cabe i).1
  by_contra! h
  have r := Nat.pow_le_pow_right (by decide : 0<3) (Nat.succ_le_of_lt h)
  have : 0<2^i := by positivity
  omega

theorem conserva (p : minimo (i+1)=b+1) (n c : ℕ) :
    Busca (n+3^b*c) 0 i ↔ Busca n 0 i := by
  obtain ⟨v,h⟩ := pow_dvd_pow 3 (anterior p)
  have r := fecha (n:=n) (D:=0) (d:=0) (K:=i) (g:=i) le_rfl
    (by omega) (v*c)
  rw [paso,pow_zero,one_mul,←mul_assoc,←h] at r
  exact r

theorem estrena (h : Base n H) (t : i+1≤H) (a : Activa (i+1)) :
    ∃b c,minimo (i+1)=b+1 ∧ 1≤c ∧ c≤2 ∧
      Busca (n+3^b*c) 0 (i+1) ∧ ¬Busca (n+3^b*c) 0 i := by
  obtain ⟨u,e,p⟩ := h.2 i t a
  obtain ⟨c,l,q⟩ := abre u i
  have v := trito e p q
  have b : 1≤c := by
    by_contra! w
    rw [show c=0 by omega,mul_zero,add_zero] at v
    exact h.1 ⟨i+1,t,v⟩
  refine ⟨_,c,p,b,l,⟨_,le_rfl,v⟩,?_⟩
  rw [conserva p]
  rintro ⟨k,d,z⟩
  exact h.1 ⟨k,by omega,z⟩

theorem primera_hora (h : Base n H) (v : H*2^H<n) (t : i+1≤H) (a : Activa (i+1)) :
    ∃b c,minimo (i+1)=b+1 ∧ 1≤c ∧ c≤2 ∧ Esquina (n+3^b*c) 0 (i+1) := by
  obtain ⟨b,c,p,w,l,u,r⟩ := estrena h t a
  obtain ⟨k,f,g⟩ := relacion u
  have e : ¬Realiza (n+3^b*c) 0 i := by
    rw [real_cero]
    · exact r
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : i≤H)
      (Nat.pow_le_pow_right (by decide) (by omega : i≤H))) (by omega)
  have z : k=i+1 := by
    by_contra o
    exact e ⟨k,by omega,g⟩
  subst k
  refine ⟨_,_,p,w,l,g,?_⟩
  intro d j k m y
  have de : d=0 := by omega
  subst d
  refine ⟨rfl,?_⟩
  by_contra b
  exact e ⟨_,by omega,y⟩

end CodexBAvocetasElMismoDestinoCertificaTodasLasHorasActivas
#print axioms CodexBAvocetasElMismoDestinoCertificaTodasLasHorasActivas.anterior
#print axioms CodexBAvocetasElMismoDestinoCertificaTodasLasHorasActivas.conserva
#print axioms CodexBAvocetasElMismoDestinoCertificaTodasLasHorasActivas.estrena
#print axioms CodexBAvocetasElMismoDestinoCertificaTodasLasHorasActivas.primera_hora
