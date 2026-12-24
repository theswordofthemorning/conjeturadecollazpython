import CodexBElLogaritmoEsNecesario
import CodexBUnaCopiaEnCadaFranja

/- Codex B · R364. En cualquier franja suficientemente grande cabe una copia simultánea de cada clase pequeña con la misma lista prescrita de roturas. -/
namespace CodexBTodasLasClasesConLasMismasAlarmas
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaDistanciaEntreCambios (intervalo)
open CodexBElSiguienteSegundoIndice (orden otra salto basico crece)
open CodexBTresBloquesDobles (Doble gira)
open CodexBGirarAdelantaLaPareja (desde doble no_gira)
open CodexBFibonacciEnLasPrimerasParejas (Banda Escala tres dos)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia exactamente comienzo)
open Finset Classical
open CodexBCuantasParejasTomaUnaSemilla (posicion cuadrado lista cambios)
open CodexBLongitudDeUnaCopia (por_fecha copia)
open CodexBDosBloquesDeParidad (criterio)
open CodexBLaUltimaAlarmaAparente (tope fin ultima limpio)
open CodexBCuantasParejasTomaUnaSemilla (primer)
open CodexBElInicioDeCadaCambio (unica)
open CodexBElPeriodoBreveDelCentro (Cerca Tramo copia_a diferentes paso comun empuja)
open CodexBLaFronteraIzquierda (anterior solo_una ultimo dos_juntas)
open CodexBCuatroConIndicePequeno (Cortas Buena cuatro a_lo_sumo_dos)
open CodexBElPeriodoLlegaAlSegundo (pasa quedan)
open CodexBElCuartoObligaAGirar (descarta)
open CodexBCuatroEnUnaFranjaDeCambios (franja cardinal_dos)
open CodexBLogaritmoDeLosCambios (avanza tramos dobla logaritmo)
open CodexBUnaListaDeTodosLosCambios (finReal aparentes aparente final)
open CodexBCuantasFalsasAlarmasEnTotal (limite cuenta total separacion)
open CodexBUnaCopiaYUnBit (Primitiva primera amplia)
open CodexBRamificacionDeUnaFecha (X Sale juntos conserva compara)
open CodexBUnComienzoEnCualquierSubfamilia (Alarma Rotura elige exacta prepara siguiente)
open CodexBEscaleraDeFalsasAlarmas (nivel Cadena formula crece base avanza identidad unica_rama)
open CodexBElLogaritmoEsNecesario (todas alarma)
open CodexBUnaCopiaEnCadaFranja (Franja Cabe Codigo simultanea clase conserva_pares)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b u v h g d N B : ℕ}
set_option maxHeartbeats 3000000

variable {M : ℕ}

theorem franja (w : 0<M) (j m : ℕ) :
    ∃ C K N, 0<C ∧ ∀ Y≥j, ∃ f : ℕ → ℕ,
      Set.InjOn f {x | Cabe C Y x} ∧
      ∀ x, Cabe C Y x → Franja M (j%M) m Y (f x) ∧
        Codigo K N x (f x) ∧ ∃ t, f x=j+M*t := by
  obtain ⟨C,K,N,p,g⟩ := simultanea w m
  refine ⟨C,K,N,p,fun Y l=>?_⟩
  obtain ⟨f,u,v⟩ := g (j%M) (Nat.mod_lt _ w) Y
  refine ⟨f,u,fun x a=>?_⟩
  obtain ⟨t,c⟩ := v x a
  have b : j≤f x := l.trans t.2.1.le
  obtain ⟨k,r⟩ := (Nat.modEq_iff_dvd' b).mp (show j ≡ f x [MOD M] from t.1.symm)
  exact ⟨t,c,k,by omega⟩

theorem copia (h : 0<a) (c : Nat.Coprime 2 q) (x n m : ℕ) :
    ∃ j C K N, 0<C ∧ ∀ Y≥j, ∃ f : ℕ → ℕ,
      Set.InjOn f {y | Cabe C Y y} ∧
      ∀ y, Cabe C Y y → Y<f y ∧ m*f y<(m+1)*Y ∧ Identicos y (f y) ∧
        Codigo K N y (f y) ∧ (∃ t, f y=X x a q t) ∧
        Cadena (f y) a (n+1) ∧ ∀ k<n, Alarma (f y) (nivel a (k+1)) := by
  obtain ⟨z,b,g⟩ := unica_rama h c x (n+1)
  let d := nivel a (n+1)-a
  let M := 2^a*q*2^d
  have u : 0<q := Nat.pos_of_ne_zero (fun p=>by rw [p] at c;revert c;decide)
  obtain ⟨C,K,N,p,t⟩ := franja (by unfold M;positivity : 0<M) (X x a q z) m
  refine ⟨X x a q z,C,K,N,p,fun Y l=>?_⟩
  obtain ⟨f,v,w⟩ := t Y l
  refine ⟨f,v,fun y i=>?_⟩
  obtain ⟨r,k,s,e⟩ := w y i
  have o : f y=X x a q (z+2^d*s) := by rw [e];unfold M X;ring
  have z0 : z%2^d=z := Nat.mod_eq_of_lt b
  have A : Cadena (f y) a (n+1) := by
    rw [o,g,show nivel a (n+1)-a=d by rfl,Nat.add_mul_mod_self_left,z0]
  exact ⟨r.2.1,r.2.2,clase k,k,⟨_,o⟩,A,fun _ l=>alarma h A l⟩

end CodexBTodasLasClasesConLasMismasAlarmas
#print axioms CodexBTodasLasClasesConLasMismasAlarmas.franja
#print axioms CodexBTodasLasClasesConLasMismasAlarmas.copia
