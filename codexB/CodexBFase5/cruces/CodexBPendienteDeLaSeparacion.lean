import CodexBElAporteDelSubespacio

/- Codex B · R318. Teorema condicional. De la finitud para q se
   deduce una pendiente q/(q+2) para cada diferencia no nula. -/
namespace CodexBPendienteDeLaSeparacion
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBRelojDeLosTres (reloj a_derecha copia transporta)
open CodexBDistanciaEntreDosRachas (Puro quita junta)
open CodexBLaUltimaCifraDistintaDeTres (Borde salto termino ancho plazo correccion)
open CodexBUltimoTipoSuficiente (Filas afin relojes exacta)
open CodexBFinDeLosTres (al_leer)
open CodexBCincoLetras (de_sitio)
open CodexBPalabrasDeUnSoloViaje (acorta)
open CodexBElPesoFirmaLaDiferencia (Perfil Firma Corte filas necesaria coincide)
open CodexBTodasLasDistanciasDelDibujo (Otro Admite mapa)
open CodexBCertificarLaSeparacion (Margen Inversa giro inferior cotas_perfil)
open CodexBDelHuecoALaTriangulacion (Hueco triangula garantiza)
open CodexBPerfilesPorFilas (recta_d)
open CodexBElPerfilRealizaLaDiferencia (realiza)
open CodexBElAporteDelSubespacio (Finito Lineal Abajo uniforme con_perfil)
open CodexBTreintaYSietePorBit (techo potencia)
open CodexBAlturaSegunLasCifras (libre)
open CodexBCuantasCifrasPuedenSubir (cota)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y a q A b c M K t s n i j k r L P : ℕ} {d e : ℤ}
set_option maxHeartbeats 2200000

theorem menor (h : Lineal q A) (u : d≠0) (a : 2^k≤41*d.natAbs) :
    Abajo q A k d := by
  have b := a.trans (Nat.mul_le_mul_right _ h.1)
  have c := Nat.pow_le_pow_left b q
  rw [mul_pow] at c
  exact c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Int.natAbs_pos.mpr u) (by omega)))

theorem inclinada (h : Lineal q A) (u : d≠0) (g : Otro k d) :
    Abajo q A k d := by
  rcases g with g|⟨i,r,a,L,P,rfl,p,f⟩
  · have t := CodexBDelHuecoALaTriangulacion.puros g
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : k≤5*k/2)
    have := Int.natAbs_pos.mpr u
    exact menor h u (by omega)
  exact con_perfil h p f u

theorem siempre (h : Lineal q A) (u : d≠0) (g : Ocurre k d) :
    Abajo q A k d := by
  rcases mapa.mp g with a|a|a
  · have b : ((9*2^k:ℕ):ℤ)∣d := by push_cast;exact a
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr u) (Int.natCast_dvd.mp b)
    exact menor h u (by omega)
  · exact inclinada h u a
  simpa [Abajo] using inclinada h (neg_ne_zero.mpr u) a

def Pendiente (q c : ℕ) := ∀ k : ℕ, ∀ d : ℤ, d≠0 → Ocurre k d →
    2^(q*k)≤2^c*d.natAbs^(q+2)

theorem pendiente (h : Finito q) : ∃ c, Pendiente q c := by
  obtain ⟨A,g⟩ := uniforme h
  refine ⟨A*q,fun k d u e=>?_⟩
  rw [mul_comm q k,pow_mul,pow_mul]
  exact (siempre g u e).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))

theorem altura (p : Sitio x) (l : x<2^w) (g : i≤n) :
    2^n*U^[i] x<2^(techo n+w) := by
  have h := libre p ((cota x i).trans g)
  rw [pow_add]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity : 0<2^n))
    (h.trans (Nat.mul_le_mul (potencia n) l))

theorem compara_tramos (a : Pendiente q c) (p : Sitio x) (t : Sitio y)
    (l : x<2^w) (u : y<2^w) (g : i≤n) (f : j≤n)
    (r : c+(techo n+w)*(q+2)≤q*k+n*(q+2)) :
    Igual (U^[i] x) (U^[j] y) k ↔ U^[i] x=U^[j] y := by
  refine ⟨fun h=>?_,fun b _ _=>by rw [b]⟩
  by_contra e
  let d := (U^[j] y:ℤ)-U^[i] x
  have s := a k d (by unfold d;omega) ⟨_,_,mantiene p i,mantiene t j,h,rfl⟩
  have m : 2^n*d.natAbs<2^(techo n+w) := by
    rcases le_total (U^[i] x) (U^[j] y) with b|b
    · exact (Nat.mul_le_mul_left _ (by unfold d;omega : d.natAbs≤U^[j] y)).trans_lt (altura t u f)
    exact (Nat.mul_le_mul_left _ (by unfold d;omega : d.natAbs≤U^[i] x)).trans_lt (altura p l g)
  have o := Nat.pow_lt_pow_left m (by omega : q+2≠0)
  have z := Nat.mul_lt_mul_of_pos_left o (by positivity : 0<2^c)
  rw [mul_pow,mul_left_comm,←pow_mul,←pow_mul,←pow_add] at z
  have b := Nat.mul_le_mul_left (2^(n*(q+2))) s
  rw [←pow_add,add_comm (n*(q+2))] at b
  exact (Nat.pow_le_pow_right (by decide : 0<2) r).not_gt (b.trans_lt z)

theorem dos_cuarenta_y_uno (h : Finito 22000) :
    ∃ c : ℕ, ∀ w k x y i j, Sitio x → Sitio y → x<2^w → y<2^w →
      241*w+c≤100*k → i≤k → j≤k →
      (Igual (U^[i] x) (U^[j] y) k ↔ U^[i] x=U^[j] y) := by
  obtain ⟨c,a⟩ := pendiente h
  refine ⟨c+241,fun w k x y i j p q l t b u v=>compara_tramos a p q l t u v ?_⟩
  unfold techo
  omega

end CodexBPendienteDeLaSeparacion
#print axioms CodexBPendienteDeLaSeparacion.menor
#print axioms CodexBPendienteDeLaSeparacion.inclinada
#print axioms CodexBPendienteDeLaSeparacion.siempre
#print axioms CodexBPendienteDeLaSeparacion.pendiente
#print axioms CodexBPendienteDeLaSeparacion.altura
#print axioms CodexBPendienteDeLaSeparacion.compara_tramos
#print axioms CodexBPendienteDeLaSeparacion.dos_cuarenta_y_uno
