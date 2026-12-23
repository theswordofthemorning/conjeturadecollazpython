import CodexBElUltimoBloque

/- Codex B · R251. Olvidar la distinción B/E. Cualquier lista
   de cifras 0..3 y cualquiera de los dos tipos al final
   determinan un bloque y tienen realización positiva. -/
namespace CodexBCuatroCifrasYElExtremo
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBCincoLetras (lee fila pos tipo tabla de_sitio cuatro)
open CodexBPalabrasDeCincoLetras (tiempo mantiene Dibujo)
open CodexBRetornoDeLetras (sitio pareja datos)
open CodexBUltimoTipoSuficiente (Filas inicial corta exacta)
open CodexBAlfabetoCompleto (pega)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y n k : ℕ}
set_option maxHeartbeats 1450000

def cifra (z : ℕ) := pos (lee z)
def Igual (x y n : ℕ) := ∀ i<n, cifra (U^[i] x)=cifra (U^[i] y)
def Escribe (x n : ℕ) (a : ℕ → ℕ) := ∀ i<n, cifra (U^[i] x)=a i

theorem cota (x : ℕ) : cifra x<4 := (CodexBCincoPorCuatro.limites _).2

theorem compara (p : Sitio x) (q : Sitio y) :
    Filas x y n ↔ Igual x y n ∧ U^[n] x%9=U^[n] y%9 := by
  constructor
  · exact fun h=>⟨fun i l=>congrArg pos (h.1 i l),h.2⟩
  induction n generalizing x y with
  | zero => exact fun h=>⟨fun _ l=>False.elim (by omega),h.2⟩
  | succ n ih =>
    rintro ⟨a,b⟩
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at b
    have f := ih (sitio p) (sitio q) ⟨fun i l=>by simpa only [Function.iterate_succ_apply] using a (i+1) (by omega),b⟩
    have v : fila x=fila y := pareja p q (a 0 (by omega)) (by
      rw [de_sitio (sitio p),de_sitio (sitio q)]
      exact inicial (sitio p) (sitio q) f)
    exact corta.mpr ⟨by rw [←(datos p).1,←(datos q).1,v],f⟩

theorem codigo (p : Sitio x) (q : Sitio y) :
    x ≡ y [MOD 9*2^tiempo x n] ↔ Igual x y n ∧ U^[n] x%9=U^[n] y%9 :=
  (exacta p q).symm.trans (compara p q)

theorem todos (a : ℕ → ℕ) (h : ∀ i<n, a i<4) (s : k=2 ∨ k=8) :
    ∃ x, Sitio x ∧ Escribe x n a ∧ U^[n] x%9=k := by
  induction n generalizing a with
  | zero => exact ⟨k,by unfold Sitio;omega,fun _ l=>False.elim (by omega),by simp;omega⟩
  | succ n ih =>
    obtain ⟨y,p,t,e⟩ := ih (fun i=>a (i+1)) (fun i l=>h _ (by omega : i+1<n+1))
    obtain ⟨f,r,u⟩ := cuatro (lee y) (a 0) (h 0 (by omega))
    obtain ⟨z,q,_,v,g⟩ := pega p r n
    refine ⟨z,q,?_,?_⟩
    · rintro (_|i) l
      · change pos (lee z)=_
        rw [v,u]
      rw [Function.iterate_succ_apply]
      exact (congrArg pos (g i (by omega))).symm.trans (t i (by omega))
    rw [Function.iterate_succ_apply,←de_sitio (mantiene (sitio q) n),
      ←g n le_rfl,de_sitio (mantiene p n),e]

theorem lectura (p : Sitio x) (q : Sitio y) (h : Igual x y n)
    (e : U^[n] x%9=U^[n] y%9) : x%9=y%9 :=
  inicial p q ((compara p q).mpr ⟨h,e⟩)

end CodexBCuatroCifrasYElExtremo
#print axioms CodexBCuatroCifrasYElExtremo.compara
#print axioms CodexBCuatroCifrasYElExtremo.codigo
#print axioms CodexBCuatroCifrasYElExtremo.todos
#print axioms CodexBCuatroCifrasYElExtremo.lectura

