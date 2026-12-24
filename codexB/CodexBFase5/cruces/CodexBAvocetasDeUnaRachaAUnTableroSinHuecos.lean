import CodexBAvocetasLosTresRegimenes

/- Codex B · R1044 · Avocetas. Una racha concreta fija la distancia entre tableros y el peso máximo de los controles pequeños. El plazo de los pesos grandes no depende del largo de la racha. -/
namespace CodexBAvocetasDeUnaRachaAUnTableroSinHuecos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas anade todas)
variable {H W L M C D : ℕ}
open CodexBAvocetasLaDistanciaDeDosVecinos (Juntos Cerca unitario distancia)
open CodexBAvocetasUnaTandaComunDePares (iguala)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor conserva varios)
open CodexBAvocetasElLimiteDeLaPrimeraCopia (limiteComun vecinos tramo)
open CodexBAvocetasLasSieteFirmas (ceros)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)
open CodexBAvocetasElTramoNoCruzaElCorte (proyecta)
open CodexBAvocetasYaNoNacenRachas (recorta)
open CodexBAvocetasElAlgoritmoDelMargen (racha lectura)
open CodexBAvocetasUnaAlturaParaElPesoMinimo (Hay bajos avanza reduce una decide_peso)
open CodexBAvocetasLosDosExtremosDeUnaFirma (par non)
open CodexBVentanaTernaria (largo potencia periodo)
open CodexBAvocetasLaPrimeraRacha (Minimo positiva cotas hay anterior)
open CodexBAvocetasElPeriodoDeLasRachasMinimas (tira recoge multiplica repite vuelta)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasLaTablaDeLasAusencias (coloca tabla calcula)
open CodexBAvocetasUnImparEnLaPosicionElegida (impar_final inserta exponente)
open CodexBAvocetasDeUnaRachaATodasLasUnidades (satura elige_pares antes)
open CodexBAvocetasCuatroPasosPorPesoAdicional (aumenta superiores)
open CodexBAvocetasLaPruebaFinitaDeUnMargen (Copia Pendientes minimo techo)
open CodexBAvocetasLosTresRegimenes (tres_casos solo_una finita)
open CodexBAvocetasUnTramoDaTodoElTablero (Pequenios completo de_uno fijo)
open CodexBAvocetasDecision (tablero)
variable {q : ℕ}

theorem dos_pesos (g : Racha d W x L) :
    Semillas L (W+1) (d+largo W+4) ∧ Semillas L (W+2) (d+largo W+4) := by
  have s := satura g le_rfl
  exact ⟨todas (by omega) s (by omega),aumenta (by omega) s⟩

theorem desde_una (g : Racha d W x L) (a : d+largo W+4≤n+C)
    (c : Copia L (W+1) C) (t : tablero 0 1 L (n+C) q=true) :
    ∃ r, Pequenios W r ∧ tablero 0 1 0 n (max q r+n)=true := by
  obtain ⟨u,v⟩ := dos_pesos g
  exact de_uno (positiva g) u v c a t

theorem margen (g : Racha d W x L) (v : W+5≤n)
    (t : tablero 0 1 L (n+(d+largo W-(W+1))) q=true) :
    ∃ r, Pequenios W r ∧ tablero 0 1 0 n (max q r+n)=true :=
  desde_una g (by omega) (solo_una g) t

theorem uniforme (g : Racha d W x L) :
    ∃ r, ∀ n q, tablero 0 1 L (n+(d+largo W+4)) q=true →
      tablero 0 1 0 n (max q r+n)=true := by
  obtain ⟨u,v⟩ := dos_pesos g
  obtain ⟨r,f⟩ := fijo (positiva g) u v
    (techo (C:=d+largo W+4) (by omega) u (by omega))
  exact ⟨r,fun n q t=>f n q (by omega) t⟩

end CodexBAvocetasDeUnaRachaAUnTableroSinHuecos
#print axioms CodexBAvocetasDeUnaRachaAUnTableroSinHuecos.dos_pesos
#print axioms CodexBAvocetasDeUnaRachaAUnTableroSinHuecos.desde_una
#print axioms CodexBAvocetasDeUnaRachaAUnTableroSinHuecos.margen
#print axioms CodexBAvocetasDeUnaRachaAUnTableroSinHuecos.uniforme
