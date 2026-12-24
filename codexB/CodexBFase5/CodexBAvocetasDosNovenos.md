# Avocetas · Todos los desvíos hasta dos novenos

Codex B · R1793–1800 · [Un octavo](CodexBAvocetasOctavo.md)
· [Presupuesto fijo](CodexBAvocetasMargenDeLosFinales.md)
· [Las tablas que resultan](CodexBAvocetasSieteTablas.md).

Sea \(e=d+1\) y tomemos \(e+1\ge2\) pasos del atajo. Se exige
\(w_j(y)\ge m_j=\lceil j\log_3 2\rceil\) para \(0\le j\le e\).
El peso cuenta los impares anteriores a la posición \(j\) y ésta
empieza en cero. Sean
\[
 R_j=2^j/3^{m_j},\quad I_j=2^j/3^{w_j(y)},\quad
 S_j(y)=I_j T^j y-y,\qquad
 \Delta=M_{e+1}-S_{e+1}(y).
\]
El [máximo](CodexBAvocetasCosteExtremo.md) toma la guía
\(p_j=m_{j+1}-m_j\) en \(0\le j<e\) y un uno en \(e\).

**Con \(\Delta\le2/9\) todos los pesos hasta \(d\) coinciden
con los mínimos salvo, a lo sumo, una o dos posiciones consecutivas.
En ellas el exceso es exactamente uno.** La siguiente lista decide
cuándo se acepta cada terminación. El paso final es libre de la
condición de firmeza, pero se cobra en la pérdida.

| Posiciones con exceso hasta \(d\) | Condición adicional necesaria y suficiente |
|---|---|
| Ninguna | Los dos bits finales no son 00. |
| Sólo \(t+1\) | El bit final es uno. También sirve cero si \(d=t+1,\ w_e=m_e+1,\ R_t\le2/5\). |
| \(t+1,t+2\) | \(3/8<R_t\le2/5\), \(w_e=m_e\) y el último bit es uno. |

En las dos filas con exceso, \(p_t=0\) y \(p_{t+1}=1\).
La tabla se aplica a una palabra ya dada y firme en las posiciones
indicadas. [R1800](cruces/CodexBAvocetasLosDosQuintosDecidenElSegundoDesvio.lean), `respuesta`, es el enunciado en Lean.

## Por qué hay sólo tres filas

[R1793](cruces/CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso.lean) reescribe la identidad de [R1638](cruces/CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes.lean) como
\[
 36\Delta=9\sum_{j<e}(R_j-I_j)+U,\qquad
 U=\begin{cases}
 3(R_e-I_e)&\text{último paso impar},\\
 3R_e+9I_e&\text{último paso par}.
 \end{cases}
\]
Se dispone de ocho unidades. [R1794](cruces/CodexBAvocetasLosTresPreciosDelUltimoPaso.lean) da \(U=0\) o \(12R_e\) si
no hay exceso en \(e\), y \(U=2R_e\) o \(6R_e\) con exceso uno,
siempre en el orden impar, par. Con cualquier exceso en \(e\),
\(U\ge2R_e\).

El gasto entero hasta \(d\) de [R1669](cruces/CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores.lean) es a lo sumo tres. Abrir
un exceso cuesta dos. Mantenerlo, al menos una unidad por paso.
[R1796](cruces/CodexBAvocetasUnSoloTramoDeExcesoEnElInterior.lean) descarta todo otro exceso interior a distancia dos o más
del primero. Como la guía avanza tras la pausa, el segundo
exceso consecutivo tampoco supera uno. [R1797](cruces/CodexBAvocetasLosDosPerfilesInterioresAdmisibles.lean) obtiene los dos
perfiles y suma los cobros. Escribiendo \(x=R_t\), son \(12x\)
para uno y \(20x\) para dos. En efecto, [R1795](cruces/CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes.lean) da
\(R_{t+1}=2x,\ R_{t+2}=4x/3\).

* [R1798](cruces/CodexBAvocetasLasTerminacionesSinExcesosInteriores.lean) da las terminaciones sin cambio interior. En una pausa
  final la guía tiene \(R_e>2/3\) y el 00 cuesta demasiado.
  Si la guía avanza, el penúltimo paso debe ser impar.
* [R1799](cruces/CodexBAvocetasCuandoPuedeAcabarEnParDespuesDeUnSoloDesvio.lean) trata el primer cambio. \(1/3<x\le1/2\), así que
  \(4<12x\le6\). Con paso final impar y exceso cero o uno
  en \(e\), siempre alcanza. Un paso final par sólo cabe si
  se mantiene el exceso hasta \(e=t+2\). En tal caso se exige
  \(12x+6(4x/3)=20x\le8\).
* Con dos cambios, si \(x\le3/8\) hay otra pausa en \(t+2\).
  Persistiría el exceso en \(t+3\), que tendría que ser \(e\).
  Pero \(20x+2(8x/3)>8\). Si \(x>3/8\), quedan menos de media
  unidad. Se exige \(U=0\) y \(20x\le8\), lo que da la última
  fila.

## Cómo generar las palabras sin recorrer los orígenes

Se empieza siempre desde la guía con el último uno. Las opciones
siguientes se toman por separado y se quitan duplicados.

1. Dejar la palabra o imponer 10 o 11 como últimos dos bits.
2. En una pausa \(t\le e-2\), cambiar 01 por 10. Si \(t+2<e\)
   y hay pausa en \(e-1\), también se puede cambiar el final 01
   por 11 en esa misma palabra.
3. Si \(t=e-2\) es pausa, la terminación 011 también se puede
   sustituir por 111, y por 110 cuando \(R_t\le2/5\).
4. Para \(t+3\le e\), con \(3/8<R_t\le2/5\), se puede
   sustituir 011 por 110.

La generación sale de las diferencias entre pesos sucesivos de
la tabla. En la última regla la guía avanza las dos veces tras
la pausa. El [control independiente](control/CodexBAvocetasDosNovenos.py)
ensaya estas reglas y las contrasta con órbitas del atajo.
