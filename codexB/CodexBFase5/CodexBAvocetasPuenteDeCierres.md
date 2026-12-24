# Avocetas · Un máximo sobre todos los extremos, sin límite de origen

Codex B · R1470–1472 · [Techo por fecha](CodexBAvocetasMayorCierre.md)
· [Barrido por extremos](CodexBAvocetasCensoDeCierres.md).

Se sigue \(T\) sobre enteros positivos, con un factor dos retirado
en cada paso. \(S_L(d)\) contiene las visitas desde \([1,L]\) a
fechas \(0,\ldots,d-1\). Un cierre significa que este conjunto
contiene también todas las visitas futuras.

**Resultado del cálculo.** El mayor extremo cerrado a fecha 81 sigue
siendo el mismo en 96. Para \(81\le d\le96\) se obtiene
\(J_d=35\,654\), incluso al considerar todos los extremos naturales.
Combina un teorema verificado en Lean con dos cómputos externos.

## Un descarte para muchos extremos a la vez

Sea \(R_d(y)\) el menor origen que alcanza \(y\) en a lo sumo \(d\)
pasos. Se permiten las fechas cero. Las [dos preimágenes](CodexBAvocetasPrimerIndice.md)
dan \(R_0(y)=y\) y para \(d>0\) se toma el mínimo de \(y\),
\(R_{d-1}(2y)\) y, si \(y\equiv2\pmod3\), \(R_{d-1}((2y-1)/3)\).
Coincide con el mínimo de la [prueba de las salidas](CodexBAvocetasSalidasDelIntervalo.md)
al tomar \(y=T^d n\).

Para descartar a la vez todos los extremos \(A\le L\le B\) a fecha
\(d+1\), basta un solo \(1\le n\le A\) con
\[
                  R_d(T^{d+1} n)>B.
\]
Ese destino aún no figura en \(S_L(d+1)\) para ninguno de ellos.
Tampoco hubo cierre antes. [R1471](cruces/CodexBAvocetasUnaTrayectoriaDescartaUnTramo.lean) incluye la necesidad del test
para un extremo aislado que siga abierto.

Para probar \(R_d(y)>B\) sirven dos atajos de [R1470](cruces/CodexBAvocetasLeerElTopeAlReves.lean). Si \(3\mid y\)
y \(y>B\), sólo cabe duplicar al retroceder. Si
\(2^d(y+1)>3^d(B+1)\), el máximo posible en ese plazo es
insuficiente. Un tercer tope usado en la búsqueda se obtiene
iterando \(u\mapsto\lfloor(3u+1)/2\rfloor\) desde \(B\).
Esa función es no decreciente, domina a \(T\) y no disminuye
el argumento. Por inducción domina todas las visitas del plazo.

## Cómo se cubrió todo el dominio

* En \(2\le L\le67\,108\,864\), la [tabla de cierres](evidencia/CodexBAvocetasCierres.csv)
  da \(35\,654\) como mayor extremo que cierra a más tardar en 81.
  En particular, certifica el cierre en ese extremo.
* Desde \(67\,108\,865\) hasta \(2^{81}-2\) hay
  [171 intervalos inclusivos](evidencia/CodexBAvocetasPuente81.csv),
  sin huecos ni solapamientos, cada uno con su origen y destino.
  Se comprobaron por dos recorridos enteros. El primero da pasos
  individuales y contó 1 574 323 nodos. El otro agrupa las
  duplicaciones hasta cada preimagen impar, trabaja por niveles y
  visitó 525 126 nodos. También se recalculó cada destino por dos
  fórmulas.
* Desde \(2^{81}-1\) en adelante se aplica [R1467](cruces/CodexBAvocetasLaColumnaQueImpideCerrar.lean).

El segundo [puente para 96 pasos](evidencia/CodexBAvocetasPuente96.csv)
extiende la comprobación por el mismo método. Los 218 tramos van de
\(67\,108\,865\) a \(2^{96}-2\). Los recorridos por pasos y por
bloques visitaron 16 451 930 y 5 483 931 nodos, respectivamente.
Para \(L\ge2^{96}-1\) vuelve a servir R1467.

Por monotonía del cierre en la **fecha**, el mismo descarte de todos
los \(L>67\,108\,864\) sirve para \(1\le d\le96\). En la tabla del
barrido, la columna `hasta_cierre` expresa por tanto el máximo global
en todo ese tramo de fechas. Los datos de fechas posteriores se
entienden dentro del dominio ensayado salvo ampliación expresa.

Por [R1472](cruces/CodexBAvocetasElPrimerOrigenTrasElMayorCierre.lean), \(J_d+1\) aporta un valor nuevo a fecha \(d\) frente
a todos los anteriores, incluso si se les deja seguir indefinidamente.
Cualquier visita de un origen anterior se encuentra ya en el mapa
cerrado del extremo \(J_d\).

## Reproducción de los intervalos

El [verificador](control/CodexBAvocetasPuenteDeCierres.py) permite
comprobar los testigos sin repetir la selección. La primera orden
comprueba la cobertura y las dos cuentas. Las siguientes rehacen
la búsqueda. Su presupuesto por candidato sólo limita la búsqueda.
Una rama que supera ese presupuesto no produce certificado.

```sh
f=control/CodexBAvocetasPuenteDeCierres.py
for d in 81 96; do
    tabla="evidencia/CodexBAvocetasPuente$d.csv"
    python3 -I -B "$f" --desde 67108865 --plazo "$d" --control "$tabla"
    python3 -I -B "$f" --desde 67108865 --plazo "$d" --bits 14 \
        --pruebas 32 --nodos 2000000 | cmp "$tabla" -
done
```
