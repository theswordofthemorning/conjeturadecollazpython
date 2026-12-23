import CodexBFinDeLosTres

/- Codex B · R253. Salvo la palabra de puros tres, cada
   lista no vacía tiene un único tipo de cierre. Con puros
   tres hay dos cierres para longitudes pares y ninguno para
   impares. Se habla de tipos y no de ciclos de enteros. -/
namespace CodexBCuandoCierranCuatroCifras
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee pos tabla de_sitio)
open CodexBOchoFilas (U)
open CodexBRetornoDeLetras (datos sitio)
open CodexBPalabrasDeCincoLetras (tiempo mantiene)
open CodexBCuatroCifrasYElExtremo (cifra Igual Escribe compara lectura todos)
open CodexBFinDeLosTres (recupera)
open CodexBResiduoDeCualquierBloque (Vuelta)
open CodexBUltimoTipoSuficiente (Filas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y n k : ℕ} {a : ℕ → ℕ}
set_option maxHeartbeats 1450000

def Tiene (a : ℕ → ℕ) (n : ℕ) := ∃ i<n, a i≠3
def Cierra (a : ℕ → ℕ) (n k : ℕ) :=
  ∃ w, Vuelta w n ∧ Escribe w n a ∧ w%9=k

theorem inicio (p : Sitio x) (q : Sitio y) (h : Tiene a n)
    (u : Escribe x n a) (v : Escribe y n a) : x%9=y%9 := by
  obtain ⟨i,l,t⟩ := h
  have g : Igual x y (i+1) := fun j b=>(u j (by omega)).trans (v j (by omega)).symm
  rw [←de_sitio p,←de_sitio q,recupera p q g (by rw [u i l];exact t)]

theorem unico (b : ∀ i<n, a i<4) (h : Tiene a n) : ∃! k, Cierra a n k := by
  obtain ⟨x,p,t,_⟩ := todos a b (Or.inl rfl)
  obtain ⟨w,r,f,v⟩ := todos a b (show x%9=2 ∨ x%9=8 from p)
  have u := inicio p r h t f
  have l : 0<n := by obtain ⟨i,g,_⟩ := h;omega
  refine ⟨x%9,⟨w,⟨r,l,v.trans u⟩,f,u.symm⟩,?_⟩
  rintro k ⟨y,s,d,rfl⟩
  exact inicio s.sitio p h d t

theorem filas (p : Vuelta w n) (q : Vuelta x n) (h : Tiene a n)
    (u : Escribe w n a) (v : Escribe x n a) : Filas w x n :=
  (compara p.sitio q.sitio).mpr ⟨fun i l=>(u i l).trans (v i l).symm,
    p.vuelve.trans ((inicio p.sitio q.sitio h u v).trans q.vuelve.symm)⟩

theorem alterna (p : Sitio x) (h : cifra x=3) : U x%9+x%9=10 := by
  rw [←de_sitio p,←de_sitio (sitio p),←(datos p).1,←(datos p).2]
  rw [cifra,←(datos p).1] at h
  revert h
  cases CodexBCincoLetras.fila x <;> decide

theorem puros (p : Sitio x) (h : ∀ i<n, cifra (U^[i] x)=3) :
    (n%2=0 ∧ U^[n] x%9=x%9) ∨ (n%2=1 ∧ U^[n] x%9+x%9=10) := by
  induction n with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ n ih =>
    have u := ih (fun i l=>h i (by omega))
    have t := alterna (mantiene p n) (h n (by omega))
    rw [Function.iterate_succ_apply']
    omega

theorem paridad (l : 0<n) (h : ∀ i<n, a i=3) :
    Cierra a n k ↔ n%2=0 ∧ (k=2 ∨ k=8) := by
  constructor
  · rintro ⟨x,p,u,rfl⟩
    have f := puros p.sitio (fun i g=>(u i g).trans (h i g))
    have b := p.vuelve
    have c := p.sitio
    unfold Sitio at c
    omega
  rintro ⟨t,v⟩
  obtain ⟨x,p,g,u⟩ := todos a (n:=n) (fun i s=>by rw [h i s];decide) v
  have f := puros p (fun i z=>(g i z).trans (h i z))
  exact ⟨x,⟨p,l,by omega⟩,g,by omega⟩

theorem incierta (n : ℕ) :
    ∃ x y, Sitio x ∧ Sitio y ∧ Igual x y n ∧ x%9≠y%9 := by
  have t : ∀ i<n, (fun _ : ℕ=>(3:ℕ)) i<4 := fun _ _=>(by decide : (3:ℕ)<4)
  obtain ⟨x,p,g,u⟩ := todos _ t (Or.inl rfl)
  obtain ⟨y,q,h,v⟩ := todos _ t (Or.inr rfl)
  have f := puros p g
  have b := puros q h
  exact ⟨x,y,p,q,fun i l=>(g i l).trans (h i l).symm,by omega⟩

end CodexBCuandoCierranCuatroCifras
#print axioms CodexBCuandoCierranCuatroCifras.inicio
#print axioms CodexBCuandoCierranCuatroCifras.unico
#print axioms CodexBCuandoCierranCuatroCifras.filas
#print axioms CodexBCuandoCierranCuatroCifras.alterna
#print axioms CodexBCuandoCierranCuatroCifras.puros
#print axioms CodexBCuandoCierranCuatroCifras.paridad
#print axioms CodexBCuandoCierranCuatroCifras.incierta

