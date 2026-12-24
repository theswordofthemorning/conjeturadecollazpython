import CodexBDiferenciaDeDosLecturas

/- Codex B · R304. El coste de los treses es el tiempo exacto.
   Su longitud fija la correspondencia entre tipos al entrar y al salir. -/
namespace CodexBRelojDeLosTres
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBCincoLetras (tabla inicio fin pos)
open CodexBOchoFilas (origen concreta avanza)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y n i j k r L P : ℕ} {d : ℤ}
set_option maxHeartbeats 1750000

theorem inicio_tres (p : Sitio x) (g : cifra x=3) :
    (x%9=2 ∧ U x%9=8 ∧ largo x=3) ∨
    (x%9=8 ∧ U x%9=2 ∧ largo x=2) := by
  obtain ⟨f,k,rfl⟩ := (show ∃ f k, x = inicio f k from ⟨_,_,origen p⟩)
  rw [cifra,(concreta f k).2.1] at g
  rw [(avanza f k).1,largo,(concreta f k).1]
  cases f <;> simp [tabla,inicio,fin,pos] at g ⊢ <;> omega

theorem recorta (g : Racha x (r+1)) : Racha (U x) r :=
  fun i h=>by simpa only [Function.iterate_succ_apply] using g (i+1) (by omega)

theorem reloj (p : Sitio x) (g : Racha x r) :
    tiempo x r=costo x r ∧ U^[r] x%9=(if r%2=0 then x%9 else 10-x%9) := by
  induction r generalizing x with
  | zero =>
    simp [tiempo,costo];split <;> decide
  | succ r ih =>
    obtain ⟨h,k⟩ := ih (sitio p) (recorta g)
    rw [tiempo,h,Function.iterate_succ_apply,k]
    have a : cifra x=3 := g 0 (by omega)
    unfold costo
    rcases inicio_tres p a with ⟨l,b,u⟩|⟨l,b,u⟩ <;>
      rw [l,b,u] <;> split_ifs <;> omega

theorem transporta (p : Sitio x) (q : Sitio y) (g : Racha x r) (h : Racha y r) :
    U^[r] x%9=U^[r] y%9 ↔ x%9=y%9 := by
  rw [(reloj p g).2,(reloj q h).2]
  split <;> omega

theorem a_derecha (p : Sitio x) (q : Sitio y) (g : Racha x r) (h : Racha y r)
    (l : U^[r] x%9=(if r%2=0 then 2 else 8))
    (u : U^[r] y%9=(if r%2=0 then 8 else 2)) :
    x%9=2 ∧ y%9=8 := by
  rw [(reloj p g).2] at l
  rw [(reloj q h).2] at u
  split_ifs at l u <;> omega

theorem copia (a : ℕ → ℕ) (h : ∀ i<k, a i<4) (r : ℕ) :
    ∃ x y, Sitio x ∧ Sitio y ∧ Igual x y k ∧
    (∀ i<k, cifra (U^[i] x)=a i) ∧
    U^[k] x%9=(if r%2=0 then 2 else 8) ∧ U^[k] y%9=(if r%2=0 then 8 else 2) := by
  obtain ⟨x,p,b,e⟩ := CodexBCuatroCifrasYElExtremo.todos a h
    (show (if r%2=0 then 2 else 8)=2 ∨ (if r%2=0 then 2 else 8)=8 by split <;> omega)
  obtain ⟨y,q,c,f⟩ := CodexBCuatroCifrasYElExtremo.todos a h
    (show (if r%2=0 then 8 else 2)=2 ∨ (if r%2=0 then 8 else 2)=8 by split <;> omega)
  exact ⟨x,y,p,q,fun j v=>(b j v).trans (c j v).symm,b,e,f⟩

end CodexBRelojDeLosTres
#print axioms CodexBRelojDeLosTres.inicio_tres
#print axioms CodexBRelojDeLosTres.recorta
#print axioms CodexBRelojDeLosTres.reloj
#print axioms CodexBRelojDeLosTres.transporta
#print axioms CodexBRelojDeLosTres.a_derecha
#print axioms CodexBRelojDeLosTres.copia
