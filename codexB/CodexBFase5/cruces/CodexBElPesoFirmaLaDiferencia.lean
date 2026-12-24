import CodexBLaUltimaCifraDistintaDeTres

/- Codex B · R307. Una misma condición sobre la diferencia
   cubre todas las palabras con el mismo tiempo, peso y última cifra
   distinta de tres antes de la cola. -/
namespace CodexBElPesoFirmaLaDiferencia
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y a n i j k r L P : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

def Perfil (i a L P : ℕ) := a<3 ∧ ∃ x, Sitio x ∧
  cifra (U^[i] x)=a ∧ tiempo x i=L ∧ cuenta x i=P

def Firma (L P a r : ℕ) (d : ℤ) := ∃ u : ℤ, (9:ℤ)∣u ∧ d=2^L*u ∧
    (2:ℤ)^ancho a r ∣ 29*(3^P*u)-termino a

def Corte (x y i a r : ℕ) := Igual x y i ∧ Borde (U^[i] x) (U^[i] y) a ∧
    Racha (U (U^[i] x)) r ∧ Racha (U (U^[i] y)) r

theorem filas (p : Sitio x) (q : Sitio y) (h : Igual x y i)
    (f : cifra (U^[i] x)=a) (g : cifra (U^[i] y)=a) (l : a<3) : Filas x y i := by
  apply (compara p q).mpr
  refine ⟨h,?_⟩
  rw [←de_sitio (mantiene p i),←de_sitio (mantiene q i),
    al_leer (f.trans g.symm) (by omega)]

theorem resta (p : Sitio x) (q : Sitio y) (h : Filas x y i) :
    ∃ u : ℤ, (9:ℤ)∣u ∧ (y:ℤ)-x=2^tiempo x i*u ∧
      (U^[i] y:ℤ)-U^[i] x=3^cuenta x i*u := by
  have f := Nat.modEq_iff_dvd.mp ((exacta p q).mp h)
  push_cast at f
  obtain ⟨v,e⟩ := f
  refine ⟨9*v,dvd_mul_right _ _,by rw [e];ring,?_⟩
  have b := congrArg (fun n : ℕ=>(n:ℤ)) (afin p q h)
  push_cast at b
  apply mul_left_cancel₀ (show (2:ℤ)^tiempo x i≠0 by positivity)
  linear_combination b+3^cuenta x i*e

theorem necesaria (p : Sitio x) (q : Sitio y) (f : Corte x y i a r) :
    Firma (tiempo x i) (cuenta x i) a r ((y:ℤ)-x) ∧
    tiempo y (i+(r+1))=tiempo x i+ancho a r ∧
    tiempo y (i+(r+1))≤tiempo x (i+(r+1)) := by
  obtain ⟨h,b,u,v⟩ := f
  have z := filas p q h b.1 b.2.1 b.2.2.1
  obtain ⟨w,j,k,g⟩ := resta p q z
  have c := correccion (mantiene p i) (mantiene q i) b u v
  rw [g] at c
  obtain ⟨l,s⟩ := plazo (mantiene p i) (mantiene q i) b u v
  rw [suma y,suma x,←(relojes p q z).1]
  exact ⟨⟨w,j,k,c⟩,by rw [l],Nat.add_le_add_left s _⟩

theorem coincide (h : Firma L P a r d) (g : Firma L P a r e) :
    (9:ℤ)*2^(L+ancho a r)∣d-e := by
  obtain ⟨u,t,rfl,h⟩ := h
  obtain ⟨v,l,rfl,g⟩ := g
  have k := dvd_sub h g
  rw [show (29:ℤ)*(3^P*u)-termino a-(29*(3^P*v)-termino a)=
    (29*3^P)*(u-v) by ring] at k
  have b : Nat.Coprime (2^ancho a r) (29*3^P) :=
    (Nat.Coprime.mul_right (by decide : Nat.Coprime 2 29)
      ((by decide : Nat.Coprime 2 3).pow_right _)).pow_left _
  have z := quita (d:=u-v) b (by push_cast;exact k)
  push_cast at z
  rw [pow_add,←mul_sub,mul_left_comm]
  exact mul_dvd_mul_left _ (junta (dvd_sub t l) z)

end CodexBElPesoFirmaLaDiferencia
#print axioms CodexBElPesoFirmaLaDiferencia.filas
#print axioms CodexBElPesoFirmaLaDiferencia.resta
#print axioms CodexBElPesoFirmaLaDiferencia.necesaria
#print axioms CodexBElPesoFirmaLaDiferencia.coincide
