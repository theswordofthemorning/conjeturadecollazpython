# Avocetas · La excepción a distancia seis

Codex B · [Tablero](CodexBAvocetasMatrizDeUnReloj.md)
· [Lector de descarte](CodexBAvocetasLectorEntero.md)
· [Visitas de las guías](CodexBAvocetasSeisEnLaGuia.md).

Se usa el mapa abreviado \(T\), con \(T(2v)=v,\ T(2v+1)=3v+2\).
Para \(z\ge0\), \(w_k(z)\) cuenta impares antes de los primeros
\(k\) pasos. Sea \(I_k(z)=2^k/3^{w_k(z)}\). Se supone que
\(1\le\alpha<3/2\) y \(I_k(z)\le\alpha<3I_k(z)\) para \(0\le k\le L\).

**La reunión ordenada de \(z\) con \(z+6\) en \(L\) pasos equivale a**

\[
 L\ge33,\qquad \frac{1024}{729}\le\alpha<\frac{262144}{177147}.
\]

Se pide igualdad de las visitas y de los pesos en \(L\), además de
\(w_k(z)\le w_k(z+6)\) en cada prefijo hasta \(L\).
Por [R1961](cruces/CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos.lean) esto se reproduce al copiar el resto módulo \(2^L\)
y se conserva al prolongar después de la reunión.

* [R1962](cruces/CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres.lean) certifica un único ejemplo para toda la banda.
  Los enteros 2 562 689 529 y 2 562 689 535 llegan a 3 120 703 355
  en 33 pasos con 21 impares cada uno. Al paso 32 siguen separados.
* [R1963](cruces/CodexBAvocetasSoloUnaBandaParaLaReunionASeis.lean) descarta por cálculo en el núcleo los dos intervalos
  exteriores completos, para cualquier largo. En la banda, reunirse
  antes de 33 implicaría igualdad al paso 32 en el ejemplo.

## Cuándo aparece en el tablero

Póngase \(f_i=\lfloor i\log_3 2\rfloor,\ E_i=2^i/3^{f_i}\).
Para una trayectoria doble de semilargo \(M\ge33\), las filas
activas \(0\le i\le M\) con reunión ordenada en esta columna son
exactamente aquellas con \(E_i\) en la banda. Se cuenta desde cero.

[R1964](cruces/CodexBAvocetasDosRotacionesEnLaBandaDeSeis.lean) y [R1965](cruces/CodexBAvocetasElCorteQueEligeEntreDiecinueveYVeintisiete.lean) dan la regla del siguiente índice. Si \(E_i<729/512\),
se suma 27. En los demás casos se suma 19. Se excluyen todos los
índices intermedios. Los primeros son 10, 37, 56, 75 y 102.
Por [R1966](cruces/CodexBAvocetasElPrimerRetornoASeisYTodasSusEsperas.lean) todo bloque de 27 índices consecutivos de la sucesión
infinita tiene una aparición. El bloque de 11 a 36 carece de ella.
En una tabla finita se trunca en \(M\).

**El obstáculo es la entrada impar**. El perfil inverso con los dos
pasos previos de [R1904](cruces/CodexBAvocetasDosPasosFijanElRestoDeLaGuia.lean) produce \(z\equiv1\bmod3\). También \(z+6\)
tiene resto uno. Todo paso impar acaba en resto dos. Por [R1967](cruces/CodexBAvocetasLaExcepcionSeRepiteYNoAportaElPasoImpar.lean) no
se puede anteponer ese paso a la vecina. La columna seis es un
control positivo fuera de las admitidas en [R1957](cruces/CodexBAvocetasUnaMatrizDeIgualdadesDecideTodosLosPresupuestos.lean). El encuentro no
determina si hay plazos uniformes.
