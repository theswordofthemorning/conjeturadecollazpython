import CodexBElPesoFirmaLaDiferencia

/- Codex B · R308. Se elige una palabra con el perfil solicitado,
   se prolonga por los dos extremos y se desplazan los orígenes.
   La condición de diferencia es suficiente. -/
namespace CodexBElPerfilRealizaLaDiferencia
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y a n i j k r L P : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

theorem cola (h : ∀ j < i+(r+1), cifra (U^[j] x)=(if j ≤ i then cifra (U^[j] y) else 3)) :
    Racha (U (U^[i] x)) r := by
  intro j l
  have z := h (j+(i+1)) (by omega)
  rw [ite_eq_right (by omega),Function.iterate_add_apply,Function.iterate_succ_apply'] at z
  exact z

theorem modelo (p : Perfil i a L P) (r : ℕ) :
    ∃ x y, Sitio x ∧ Sitio y ∧ Igual x y (i+(r+1)) ∧ Corte x y i a r ∧
    tiempo x i=L ∧ cuenta x i=P := by
  obtain ⟨t,w,g,f,rfl,rfl⟩ := p
  let s := fun j=>if j ≤ i then cifra (U^[j] w) else 3
  have b (j : ℕ) (_ : j < i+(r+1)) : s j<4 := by
    unfold s
    split
    · exact CodexBCuatroCifrasYElExtremo.cota _
    decide
  obtain ⟨x,y,u,v,h,c,z,d⟩ := copia s b r
  have e : ∀ j < i+(r+1), cifra (U^[j] y)=s j := fun j l=>(h j l).symm.trans (c j l)
  have a₁ : cifra (U^[i] x)=a := by simpa [s,f] using c i (by omega)
  have a₂ : cifra (U^[i] y)=a := by simpa [s,f] using e i (by omega)
  have l : Igual x w i := fun j hj=>by simpa only [s,ite_eq_left hj.le] using c j (by omega)
  have k := relojes u g (filas u g l a₁ f t)
  have j := cola (x:=x) (y:=w) (r:=r) (i:= i) c
  have m := cola (x:=y) (y:=w) (r:=r) (i:= i) e
  rw [show i+(r+1)=r+(i+1) by omega,Function.iterate_add_apply,Function.iterate_succ_apply'] at z d
  have o := a_derecha (sitio (mantiene u i)) (sitio (mantiene v i)) j m z d
  exact ⟨x,y,u,v,h,⟨acorta h (by omega),⟨a₁,a₂,t,o⟩,j,m⟩,k⟩

theorem realiza (p : Perfil i a L P) (g : Firma L P a r d) :
    Ocurre (i+(r+1)) d := by
  obtain ⟨x,y,u,v,h,c,rfl,rfl⟩ := modelo p r
  obtain ⟨t,w,f⟩ := necesaria u v c
  exact traslada u v h f (by rw [w];exact coincide g t)

end CodexBElPerfilRealizaLaDiferencia
#print axioms CodexBElPerfilRealizaLaDiferencia.cola
#print axioms CodexBElPerfilRealizaLaDiferencia.modelo
#print axioms CodexBElPerfilRealizaLaDiferencia.realiza
