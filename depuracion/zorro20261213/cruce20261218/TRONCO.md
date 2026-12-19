# Llevar los paquetes de llegada a 1 a un destino arbitrario

La nueva operación es **elegir primero el destino y retener muchas rutas con dos tiempos comunes**. El árbol en la cuenta de Banthia parte de 5 y sus hojas se separan por altura. Para un destino variable, el tamaño del origen puede superar cualquier módulo ternario elegido de antemano. Aquí se controla la anchura a tiempos fijos y se mantiene la separación aun en ese caso. La segunda mejora protege la primera entrada contando el primer cruce de una barrera de dilatación.

## Resultados finitos

Usamos \(C,T\) como en [la comparación inicial](LECTURA.md), \(o(x)\) para la parte impar y \(S(y)=o(3y+1)\) para \(y\) impar positivo. Cada fila da un conjunto de **orígenes impares distintos** en \(N/3<n<N\). Si \(N\ge 2^h L\), su cardinal \(a\) cumple \(2^c L a\ge N\), sin redondear \(N/2^c\) hacia abajo.

| Suceso y dominio | \(L\) | \(h\) | \(c\) |
| --- | ---: | ---: | ---: |
| Primera entrada de \(S\) en \([1,B]\) por \(b\), impar, \(b\le B,\ 3\nmid b\) | \(B\) | 841393 | 424738 |
| Primera entrada de \(C\) por \(b\), \(b\le B<2b,\ 3\nmid b\) | \(22b\) | 841393 | 424738 |
| Visita a \(b\) impar, \(3\nmid b\), con `Piso b` | \(b\) | 840164 | 423509 |

En la primera fila existe un \(i\le3.47606\ln(n/B)\) con \(S^i n=b\) y todos los \(S^j n>B\) para \(j<i\). También existe \(j\le\lfloor10.42818\ln(n/b)\rfloor\) con \(C^j n=b\). La segunda fila garantiza el último reloj para la primera fecha clásica. La tercera tiene ambos relojes con \(B=b\), sin exigir primera entrada. `Piso b` significa \(b\le64x\) para todo \(x>0\) que visite \(b\) por \(C\), incluidos los que empiezan en \(b\).

Los enunciados Lean son `Datos.umbral`, `Datos.aterriza` y `Datos.visitar` en [EntradaUniversal](lean/EntradaUniversal.lean) y [UmbralCorto](lean/UmbralCorto.lean). `Datos` contiene dos certificados finitos. [TablasInversas](lean/TablasInversas.lean) los conecta con [la cuenta](CUENTA.md) y la tabla de pesos. En `Level/Descent/Base` y `Level/Descent/Landings/Landing` de [Banthia](https://github.com/anotb/collatz-density-local/tree/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level) las dos primeras parejas de exponentes eran \(4269617743,3746232315\). El cálculo para 1 sigue aprovechando una raíz específica y tiene otras constantes.

## Dos certificados de entrada

1. `Etiquetas v` da la tabla de ramas `NewTree.RowTable` y pesos \(w(x)=v(\lfloor x/3\rfloor)\) entre 1 y \(2^{27}\) en las clases \(x\equiv2\bmod3\). Para obtener la positividad global, [EtiquetasPeriodicas](lean/EtiquetasPeriodicas.lean) conserva el testigo de las 6561 filas, demuestra que al pasar del vector de periodo \(3^{16}\) al levantado se obtiene periodo \(3^{17}\) y usa la cota superior de la tabla. [PesoPositivo](lean/PesoPositivo.lean) propaga \(w(5)>0\) por \(x\mapsto4x\). Como 4 tiene orden \(3^{17}\) módulo \(3^{18}\), los \(5\cdot4^i\) cubren precisamente las clases de cifra baja 2.
2. Un conjunto \(F\) de clases a precisión 2400 satisface `Offers` y `Deficit F 2400 8434 417321 111279984`. El [salto adicional](lean/Trits11991.lean) usa el polígono \(D=214,s=285,t=124\) y 88 bloques interiores. Da `Deficit F 2400 9591 436430 132618176`. Así, entre los \(3^{11990}\) residuos de cifra 2 módulo \(3^{11991}\), fallan a lo sumo \(2^{16981}\) a la hora de construir una ruta a \(F\). Se compara \(11990\log_2 3-132618176/65536\) con 16981, separando el caso de cero fallos. Para un éxito \(x>0\), `Routed.receiver` entrega \(t\) con \(t\bmod3^{2400}\in F\), \(T^{436430}t=x\) y una traza con 9591 pasos impares.

## Árbol común a todas las raíces \(u\equiv2\bmod3\)

En `Trace u x r e`, \(e\) cuenta divisiones por 2 y \(r\) cuenta impares. Las tres fechas son \(T^e x=u,\ C^{e+r}x=u,\ S^r o(x)=o(u)\). La rama principal es \(x\mapsto4x\) y añade \((j,k)=(0,2)\). La lateral, cuando se usa, es \(x\mapsto 2^d(2x-1)/3\), con \(d=0,1\) para conservar cifra 2, y añade \((1,1+d)\). El borde \(x=2\) permite la lateral hacia 2. Ambas se distinguen por la paridad del paso justo anterior al regreso a \(x\). Véanse [RamaInversa](lean/RamaInversa.lean) y [HojaFisica](lean/HojaFisica.lean).

La masa de la raíz vale 1. Asignamos la fracción
\[
 q=\min\left(1,\frac{76917044\,w(4x)}{2^{28}w(x)}\right)
\]
a la principal y, si queda algo, la fracción \(1-q\) a la lateral. Las filas certifican \(q\ge1/220\) y \(2^{28}w(x)(1-q)\le c\,w(y)\) con \(c=386904479\) si \(k=1\), \(207107160\) si \(k=2\). Para cada rama, incluido \(c=76917044\) en la principal,
\[
 c^{1250} (2^k)^{1127}\le (2^{28})^{1250}(3^j)^{1127}.
\]
Se parte de \(A=1\), se actualiza \(A'=\max(1,2^k A/3^j)\), y se mantienen
\[
 0<m\le1,\qquad m^{1250}A^{1127}\le w(x)^{1250},\qquad
 3^r x\le2^e u,\quad 2^e(u+1)\le3^r(x+(r+1)A).
\]
Aquí \(m\) es la masa de la rama. El reinicio en 1 se paga porque un peso positivo es entero y la masa no supera 1. El término \(r+1\) recoge el error de restar uno en cada inversión impar y la unidad añadida a la raíz. Las demostraciones inductivas están en [EscalaInversa](lean/EscalaInversa.lean), [RepartoInverso](lean/RepartoInverso.lean) y [ErrorInverso](lean/ErrorInverso.lean).

Parametrizamos el corte por \(D,K\). Se para al alcanzar \(r=D\) o \(2^K m\le1\). Mientras se siga, \((K+27)1250\le18950\cdot1127\) impone \(A\le2^{18950}\), y un último paso lo multiplica a lo sumo por 4. Para \(D\le420000\), \((D+1)4\cdot2^{18950}\le2^{19000}\). De aquí salen tres hechos.

* \(2^e\le3^r 2^{19000}\), luego \(e\le2r+19000\). La inducción termina incluso si se encadenan muchas ramas principales.
* Para \(r,e\) fijos, dos valores terminales distan menos de \(2^{19000}<3^{11991}\). El módulo ternario los distingue.
* Se tiene \(x\le2^{19000}u\). Las fichas \((r,e,x)\) de dos subárboles hermanos son disjuntas por la paridad recuperable en la bifurcación. No se presupone nada sobre ciclos de la raíz para este paso.

El presupuesto de `TreeEntropy.budget_split`, en el espacio de nombres `CollatzLocal.Narrow`, es
\[
 P(r,m)=0.0285(D-r)m-m\ln(2^K m).
\]
La suma de los presupuestos hijos domina el del padre. En un terminal ordinario \(P\le(1+0.0285D)2^{-K}\). Con \(D=420000,\ K=17050\) basta para \(2^{17040}\) fichas. Por palomar queda una pareja \((r,e)\) con al menos \(2^{17000}\) valores. Tras quitar los fallos ternarios quedan al menos \(2^{16999}\). Esta es la ruta para `Piso`. Véanse [CorteInverso](lean/CorteInverso.lean), [ArbolUniversal](lean/ArbolUniversal.lean), [TiemposIguales](lean/TiemposIguales.lean) y [RutasNumerosas](lean/RutasNumerosas.lean).

## Proteger la primera entrada

Escogemos un predecesor \(u\equiv2\bmod3\) con `Trace b u 1 d` y fuera de todo ciclo de \(T\). En [ReservaInversa](lean/ReservaInversa.lean), `lift_shift` da primero un \(y\) impar y unidad. Si está en un ciclo se lo sustituye por \(64y+21\), también unidad y con el mismo sucesor por \(S\). En seis pasos de \(T\) va a \(3y+1\). Como \(T(3y+1)=T(y)\), ambos no pueden ser periódicos a la vez. Se duplica si hace falta para la cifra 2. Para un parámetro \(R\) resultan
\[
 3^R(B+1)<2^R(o(u)+1),\qquad 2^R u\le8192\cdot3^R B.
\]
Véase [RaizSimple](lean/RaizSimple.lean). Sirve \(R=0\) para `Piso`, con \(B=b\). Para una primera entrada se podría tomar \(R=429591\), pagar todos los pasos impares de árbol y ruta y aplicar `guard_shift`. Esta prueba independiente queda en `Datos.umbral_largo` con \(h=1091459,\ c=674804\).

La mejora usa \(R=2100,\ D=414854,\ K=17056,\ W=2^{1200}\). Por \((3/2)^{2100}\in[2^{1228},2^{1229}]\),
\[
 (D+1+2B+1)W\le u\le2^{1242}B.
\]
Sea \(\lambda=2^e/3^r\). Se corta además al primer \(\lambda W<1\).

1. En los nodos conservados \(A\le\lambda W\). Por la desigualdad de la posición, \(x\ge\lambda(u+1)-(r+1)A\ge(2B+1)A\). Cada rama tiene a lo sumo un paso impar. En una traza de \(j\) impares desde \(y\) a \(x\), \(x\le 2^j S^i o(y)\) para todo \(i<j\), por inducción en la traza. Como aquí \(x>2B\), se protegen los impares previos. La parte impar de la raíz está sobre \(B\). Véase [Resguardo](lean/Resguardo.lean).
2. Al primer cruce la actualización de \(A\) da exactamente 1. Para cada pareja de fechas hay a lo sumo \(D+1\) finales de esta clase, por la anchura \(r+1\). Además \(r\le e\) y \(3^{2048}\le2^{2048} W\), luego cruzar requiere \(r\ge2048\). Con \(0.0285(D-r)\le(K-76)\ln2\) se obtiene \(P(r,m)\le-m\ln(2^{76}m)\le2^{-76}\), incluso si aún queda mucha masa.
3. El producto \((D+1)^2(2D+20)\le2^{60}\) limita el número de estas fichas. El presupuesto inicial supera 1 y el descarte cuesta a lo sumo \(2^{-16}\). Cada terminal ordinario cuesta a lo sumo \(2^{14-K}\). Quedan al menos \(2^{17041}\) fichas buenas. [DescarteBajo](lean/DescarteBajo.lean), [PresupuestoBajo](lean/PresupuestoBajo.lean), [CorteDoble](lean/CorteDoble.lean) y [PocasBajas](lean/PocasBajas.lean) formalizan el argumento con dos lotes disjuntos en cada bifurcación.
4. Fijadas las fechas como antes, quedan al menos \(2^{17000}\) valores. Si \(x\le2^{10000}B\), entonces \(A\le2^{10000}\), y la anchura para esos valores es a lo sumo \(2^{10020}\). Se restan tantos valores y además \(2^{16981}\) fallos ternarios, sin exigir que estos dos motivos de descarte sean excluyentes. Quedan al menos \(2^{16999}\) rutas útiles. Como \(x>2^{10000}B\), también se protegen los impares anteriores en el tramo de 9591 impares desde el receptor \(t\) hasta \(x\). Así se cubre la transición aunque la parte impar del receptor sea pequeña en comparación con éste. Véase [MuchasAltas](lean/MuchasAltas.lean).

## Del receptor al conjunto de orígenes

La hipótesis `Piso b` implica \(B=b\le64x\) porque \(x\) visita \(b\). En la primera entrada la construcción lo da directamente. De la traza del receptor se obtiene
\[
 2^{400000}B\le 2^{436430-2\cdot9591}x\le t
 \le 2^{421229}x\le2^{440229}u .
\]
Si \(u\le2^a B\), entonces \(N\ge2^{399922+440229+a}B\) garantiza la escala de `Offers`. Su `VisitPack` entrega palabras válidas de peso total al menos \(3/2^{266}\) y peso individual a lo sumo \(2.5t/N\). Las identidades afines, el último bit y el desplazamiento entre 0 y 1 sitúan cada fuente impar en \((N/3,N)\). El tramo de la fuente a \(t\) también queda protegido cuando se pide primera entrada. Los dos relojes se conservan con
\(70500+0.416\cdot430000\le0.861\cdot400000\), pues hay a lo sumo \(1+r+9591\le430000\) impares de \(t\) a \(b\). Se aplican por separado las escalas \(n/B\) y \(n/b\). [PuentesReloj](lean/PuentesReloj.lean) accede a tres lemas privados de la fuente mediante `import all`. La composición se comprueba en [DobleLlegada](lean/DobleLlegada.lean), [FuentesInversas](lean/FuentesInversas.lean) y [AlturaInversa](lean/AlturaInversa.lean).

El receptor alcanza a \(u\), por lo que tampoco es periódico. Las palabras de cada paquete tienen fuentes distintas. Si una fuente visitara dos hojas a fechas \(i,j\) distintas, llegaría a \(u\) en las fechas \(i+e,j+e\), imposible. [UnionInversa](lean/UnionInversa.lean) suma los cardinales sin solapamiento. Se obtiene
\[
 h=399922+440229+a,\quad c=266+440229+a-16999
\]
con \(a=13\) o \(1242\). Para la primera entrada **clásica**, `last_predecessor` busca un impar unidad \(z\) entre \(2b\) y \(22b\). La cadena de mitades tras el impar se queda por encima de \(B\) hasta llegar a \(b\). Ésta es la razón del factor \(22b\) y de la condición estricta \(B<2b\). La prueba usa `fast_join` y `fast_of_entry` de Banthia.

## Controles y alcance

[pesos.cpp](control/pesos.cpp) decodifica los enteros empaquetados de `Level/Count/Data` y levanta el vector directamente. Verifica las desigualdades de reparto en las \(129140163\) entradas. [El resultado](evidencia/pesos.txt) da mínimo 606193, máximo 134217727 y cuota mínima \(81296469734228/17885223341522944\). [tronco.py](control/tronco.py) usa enteros y fracciones para los exponentes, los recargos, los tres relojes y la conservación de masa. [La ejecución](evidencia/tronco.txt) incluye raíces pequeñas y gigantes, 2877 trayectos de prueba y 96 árboles de doble corte a escala reducida, con ambos tipos de hojas. Las pruebas universales residen en Lean. La verificación independiente de las constantes y los ejemplos no simula un árbol de \(2^{17041}\) hojas.

Para reproducir, `BAN` apunta a la revisión externa identificada arriba, `D` a esta carpeta y `TMP` a un directorio temporal con espacio para 493 MiB. El binario es opcional para el primer control y se lee localmente con el mismo orden de bytes.

```sh
g++ -std=c++17 -O3 -Wall -Wextra "$D/control/pesos.cpp" -o "$TMP/pesos"
"$TMP/pesos" "$BAN/Level/Count/Data" "$TMP/pesos.bin"
python3 -B -I "$D/control/tronco.py" --pesos "$TMP/pesos.bin" --corte 6 --pasos 75 --limite 1024
```

El conteo aporta un **suelo** de frecuencia si existe un destino del tipo indicado. Para descartarlo hace falta una cota superior independiente por debajo de ese suelo. Véase [el criterio de retiro](RETIRO_FINITO.md). Las adaptaciones de código de R. Banthia conservan [atribución](banthia/NOTICE) y [licencia](banthia/LICENSE).
