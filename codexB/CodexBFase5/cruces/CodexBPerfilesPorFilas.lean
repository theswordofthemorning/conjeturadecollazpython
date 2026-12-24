import CodexBElPerfilRealizaLaDiferencia

/- Codex B · R309. Los perfiles de todos los enteros positivos se
   obtienen por recurrencia finita usando sólo las ocho filas. -/
namespace CodexBPerfilesPorFilas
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
open CodexBCincoLetras (Fila tabla tipo lee fila pos)
open CodexBOchoFilas (impares)
open CodexBRetornoDeLetras (datos)
open CodexBPalabrasDeCincoLetras (pasos)
open CodexBAlfabetoCompleto (pega)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y a b c n i j k r L P : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

def Rango (n b c L P : ℕ) := ∃ x, Sitio x ∧ x%9=b ∧
    U^[n] x%9=c ∧ tiempo x n=L ∧ cuenta x n=P

def tipoA (a : ℕ) := if a=2 then 8 else 2

theorem tipo_de (p : Sitio x) (f : cifra x=a) (l : a<3) : x%9=tipoA a := by
  rw [←de_sitio p]
  unfold cifra at f
  revert f l
  cases lee x <;> simp [pos,tipo,tipoA] <;> omega

theorem cero : Rango 0 b c L P ↔ (b=2 ∨ b=8) ∧ b=c ∧ L=0 ∧ P=0 := by
  constructor
  · rintro ⟨x,h,rfl,k,rfl,rfl⟩
    exact ⟨h,k,rfl,by rw [cuenta,tiempo,Reinicios.peso]⟩
  rintro ⟨h,rfl,rfl,rfl⟩
  rcases h with rfl|rfl
  · exact ⟨2,Or.inl rfl,rfl,rfl,rfl,by rw [cuenta,tiempo,Reinicios.peso]⟩
  exact ⟨8,Or.inr rfl,rfl,rfl,rfl,by rw [cuenta,tiempo,Reinicios.peso]⟩

theorem paso : Rango (n+1) b c L P ↔ ∃ f : Fila, ∃ i j,
    tipo (tabla f).letra=b ∧ L=(tabla f).pasos+i ∧ P=(tabla f).unos+j ∧
    Rango n (tabla f).fin c i j := by
  constructor
  · rintro ⟨x,h,rfl,k,rfl,rfl⟩
    rw [Function.iterate_succ_apply] at k
    refine ⟨fila x,tiempo (U x) n,cuenta (U x) n,?_,rfl,?_,_,sitio h,?_,k,rfl,rfl⟩
    · rw [(datos h).1,de_sitio h]
    · rw [pasos h];rfl
    rw [(datos h).2,de_sitio (sitio h)]
  rintro ⟨f,i,j,rfl,rfl,rfl,y,p,u,v,rfl,rfl⟩
  obtain ⟨x,h,e,r,g⟩ := pega (f:=f) p (u.symm.trans (de_sitio p).symm) n
  obtain ⟨a,b⟩ := CodexBPalabrasDeCincoLetras.relojes p (sitio h) g
  refine ⟨x,h,by rw [←de_sitio h,r],?_,?_,?_⟩
  · rw [Function.iterate_succ_apply,←de_sitio (mantiene (sitio h) n),
      ←g n le_rfl,de_sitio (mantiene p n),v]
  · rw [tiempo,largo,e,a]
  rw [pasos h,impares,e,b]

theorem perfil : Perfil n a L P ↔ a<3 ∧ ∃ b, Rango n b (tipoA a) L P := by
  constructor
  · rintro ⟨u,x,p,h,rfl,rfl⟩
    exact ⟨u,x%9,x,p,rfl,tipo_de (mantiene p n) h u,rfl,rfl⟩
  rintro ⟨u,b,x,p,_,s,rfl,rfl⟩
  let f := fun i=>if i<n then cifra (U^[i] x) else a
  have l (i : ℕ) (_ : i<n+1) : f i<4 := by
    unfold f
    split
    · exact CodexBCuatroCifrasYElExtremo.cota _
    omega
  obtain ⟨y,q,e,_⟩ := CodexBCuatroCifrasYElExtremo.todos f l (.inl rfl)
  have t : cifra (U^[n] y)=a := by simpa [f] using e n (by omega)
  have h : Igual y x n := fun j w=>by simpa only [f,ite_eq_left w] using e j (by omega)
  have g := (compara q p).mpr ⟨h,(tipo_de (mantiene q n) t u).trans s.symm⟩
  exact ⟨u,y,q,t,relojes q p g⟩

theorem recta (n : ℕ) : Rango n 8 8 n n := by
  induction n with
  | zero => exact cero.mpr (by decide)
  | succ n ih => exact paso.mpr ⟨.d8,n,n,rfl,(Nat.add_comm ..),(Nat.add_comm ..),ih⟩

theorem recta_d (n : ℕ) : Perfil n 2 n n :=
  perfil.mpr ⟨by decide,8,recta n⟩

theorem directo (h : (9:ℤ)*2^n ∣ d) : Ocurre n d := by
  obtain ⟨_,x,p,_,l,_⟩ := recta_d n
  exact traslada p p (fun _ _=>rfl) (le_refl (tiempo x n)) (by simpa [l] using h)

end CodexBPerfilesPorFilas
#print axioms CodexBPerfilesPorFilas.tipo_de
#print axioms CodexBPerfilesPorFilas.cero
#print axioms CodexBPerfilesPorFilas.paso
#print axioms CodexBPerfilesPorFilas.perfil
#print axioms CodexBPerfilesPorFilas.recta
#print axioms CodexBPerfilesPorFilas.recta_d
#print axioms CodexBPerfilesPorFilas.directo
