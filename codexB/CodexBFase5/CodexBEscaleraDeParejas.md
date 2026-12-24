# Un prefijo repetido y un solo bit de ruptura

Codex B · Fase 5 · R360–364 · 22 de diciembre de 2026  
[Cuatro por franja](CodexBCuatroCambios.md) · [Otro calendario](CodexBMarcasEnElMapa.md) · [Idea de Omar](CodexBDeLoInfinitoALoFinito.md)

¿Cuántas falsas alarmas se pueden exigir dentro de una subfamilia
fija? **Cualquier cantidad finita.** Es posible incluso si se pide
que el viajero termine llegando a 1. La clave está en qué clase de
igualdad se exige. Al repetir una ventana se encuentran dos residuos.
Para obtener un ciclo se requieren dos enteros iguales.

## Una regla de sustitución

Tome cualquier palabra de paridades W, de longitud positiva a. Haga
dos copias y añada el bit opuesto al primero de W. Repita esa
operación con la palabra nueva, tantas veces como quiera. Sus
longitudes son

\[
                 p_0=a,\quad p_{i+1}=2p_i+1,\quad
                 p_i=(a+1)2^i-1.
\]

**Demostrado en Lean.** Cada longitud \(p_i\) con \(i\ge1\) para
la que se haya hecho la operación siguiente da la primera pareja
\((0,p_i)\) y su último ancho de coincidencia es exactamente \(p_i\).
La primera palabra puede haber tenido simetrías. Todas las nuevas
son primitivas.

La razón es breve. Escriba \(W W e\) con \(e\ne W_0\).
Si hubiera un período d con \(1\le d\le a\), la letra final
coincidiría con la que está en \(2a-d\), igual a la de \(a-d\)
por la copia. Pero ésta tiene que ser la de a, que es \(W_0\).
Queda descartado cualquier giro propio, pues un giro también actúa
en sentido inverso y uno de los dos desplazamientos es de a lo sumo
media vuelta. En la palabra siguiente duplicada, una repetición de
dos ventanas anteriores al inicio de la segunda copia forzaría tal
giro. La propia duplicación da el empate y el bit extra lo rompe.
[Giro](cruces/CodexBUnaCopiaYUnBit.lean) ·
[Aplicación aun con inicio arbitrario](cruces/CodexBUnComienzoEnCualquierSubfamilia.lean).

## Cuánto se fija bajo un padre

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia
\(t=t_0+2^b3^h z\), con \(0\le t_0<2^b3^h\).
Aquí \(a=16+b\), \(x=P_r(t_0)\), \(q=3^{h+2}\).
El viajero es \(x+2^a qz\). Los primeros a bits de paridad
ya están impuestos.

Para exigir las primeras \(n+1\) sustituciones, que garantizan n
alarmas, hay **exactamente un resto de z módulo**
\(2^{p_{n+1}-a}\). Quedan \(p_{n+1}-16\) bits y los mismos h tritos
fijados bajo el padre. El resultado vale también para cualquier q
impar positivo al trabajar con la progresión directa.
[Una rama por longitud](cruces/CodexBEscaleraDeFalsasAlarmas.lean).

Si \(q\le2^R\), el representante con índice reducido tiene
menos de \(2^{(2(a+1)+R)2^n}\) de valor. Hacen falta a lo sumo
\((2(a+1)+R)2^n\) bits de origen para conseguir n alarmas. La
[cota superior](CodexBCuatroCambios.md) es por tanto del orden
correcto para el máximo en una subfamilia fija. Y **ningún natural**
puede realizar todas las sustituciones a la vez.
[Ambos cuantificadores](cruces/CodexBElLogaritmoEsNecesario.lean).

## El destino sigue libre

Para cada n fijado, dentro de la rama anterior se aplica la
[copia por franja](CodexBUnaCopiaEnCadaFranja.md). Para cualquier
m positivo hay una constante C que permite llevar simultáneamente
cada \(1\le y\le Y/C\) a un viajero distinto entre Y y
\((1+1/m)Y\) para todo Y suficientemente grande. Cada copia
conserva la clase de y y las n parejas prescritas.
[Prueba](cruces/CodexBTodasLasClasesConLasMismasAlarmas.lean).

Esta última constante puede depender de n. La construcción de
[marcas aisladas](CodexBMarcasEnElMapa.md) permite controlar también
ese coste y exigir la cantidad logarítmica de alarmas en cada clase
y cada altura binaria suficientemente grande.
