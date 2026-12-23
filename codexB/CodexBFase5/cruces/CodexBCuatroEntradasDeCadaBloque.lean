import CodexBGruposDeCodigo

/- Codex B · R255. Cada bloque con un tipo final fijado
   admite cuatro extensiones a la izquierda. Se calculan sus
   signos y se itera la construcción a cualquier profundidad. -/
namespace CodexBCuatroEntradasDeCadaBloque
open Finset
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee tipo fila tabla pos cuatro de_sitio)
open CodexBOchoFilas (U)
open CodexBAlfabetoCompleto (pega)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBRetornoDeLetras (datos sitio)
open CodexBUltimoTipoSuficiente (Filas inicial corta)
open CodexBGruposDeCodigo (signo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {d w x y n k : ℕ} {i : Fin 4}
set_option maxHeartbeats 1400000

def Rama (w n : ℕ) (i : Fin 4) (x : ℕ) :=
  Sitio x ∧ pos (lee x) = i.val ∧ Filas w (U x) n

theorem cuatro_ramas (p : Sitio w) (n : ℕ) :
    ∃ z : Fin 4 → ℕ, ∀ i, Rama w n i (z i) := by
  apply Classical.axiomOfChoice
  intro j
  obtain ⟨f,t,h⟩ := cuatro (lee w) _ j.isLt
  obtain ⟨x,q,_,r,a⟩ := pega p t n
  refine ⟨x,q,by rw [r,h],fun i l=>a i l.le,?_⟩
  rw [←de_sitio (mantiene p n),←de_sitio (mantiene (sitio q) n),a n le_rfl]

theorem regla (p : Sitio w) (h : Rama w n i x) :
    signo x = if i.val<2 then 2 else if i.val=2 then -3 else if w%9=2 then -3 else 2 := by
  obtain ⟨q,a,b⟩ := h
  have f := inicial p (sitio q) b
  rw [signo,←de_sitio q,←a,←(datos q).1,f,←de_sitio (sitio q),←(datos q).2]
  cases fila x <;> decide

theorem suma (p : Sitio w) {z : Fin 4 → ℕ} (v : ∀ i, Rama w n i (z i)) :
    (∑ i, signo (z i))= -signo w := by
  rw [Fin.sum_univ_four,regla p (v 0),regla p (v 1),regla p (v 2),regla p (v 3)]
  by_cases h : w%9=2 <;> simp [signo,h]

theorem recorta {b : ℕ} (g : Filas x y (n+b)) :
    Filas (U^[b] x) (U^[b] y) n := by
  constructor
  · intro i l
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply]
    exact g.1 _ (by omega)
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply]
  exact g.2

structure Capa (w n b : ℕ) (z : Fin (4^b) → ℕ) : Prop where
  sitios : ∀ i, Sitio (z i)
  fondo : ∀ i, Filas w (U^[b] (z i)) n
  separa : ∀ i j, (∀ t<b, lee (U^[t] (z i))=lee (U^[t] (z j))) → i=j
  cuenta : (∑ i, signo (z i))=(-1:ℤ)^b*signo w

theorem capas (p : Sitio w) (n b : ℕ) : ∃ z, Capa w n b z := by
  induction b with
  | zero =>
    refine ⟨fun _=>w,fun _=>p,fun _=>⟨fun _ _=>rfl,rfl⟩,?_,?_⟩
    · intro i j _
      have u : (4:ℕ)^0=1 := rfl
      exact Fin.ext (by omega)
    simp
  | succ b ih =>
    obtain ⟨s,c⟩ := ih
    choose y h using fun i=>cuatro_ramas (c.sitios i) (n+b)
    let e : Fin (4^b) × Fin 4 ≃ Fin (4^(b+1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ _ _).symm)
    let z (i : Fin (4^(b+1))) := y (e.symm i).1 (e.symm i).2
    have f (i : Fin (4^b)) (j : Fin 4) : z (e (i,j))=y i j := by simp [z]
    refine ⟨z,fun i=>(h _ _).1,?_,?_,?_⟩
    · intro i
      obtain ⟨⟨r,j⟩,rfl⟩ := e.surjective i
      rw [f,Function.iterate_succ_apply]
      have v := recorta (b:=b) (h r j).2.2
      exact ⟨fun t l=>((c.fondo r).1 t l).trans (v.1 t l),(c.fondo r).2.trans v.2⟩
    · intro i j g
      obtain ⟨⟨r,u⟩,rfl⟩ := e.surjective i
      obtain ⟨⟨s',v⟩,rfl⟩ := e.surjective j
      have t : lee (y r u)=lee (y s' v) := by
        simpa only [Function.iterate_zero_apply,f] using g 0 (by omega)
      have m : r=s' := by
        apply c.separa
        intro a l
        have q := g (a+1) (by omega)
        rw [f,f,Function.iterate_succ_apply,Function.iterate_succ_apply] at q
        exact ((h r u).2.2.1 a (by omega)).trans (q.trans ((h s' v).2.2.1 a (by omega)).symm)
      have l : u=v := Fin.ext (by rw [←(h r u).2.1,←(h s' v).2.1,t])
      rw [m,l]
    rw [←Equiv.sum_comp e (fun i=>signo (z i)),Fintype.sum_prod_type]
    calc
      _ = ∑ i, -signo (s i) := by
        apply sum_congr rfl
        intro i _
        simp_rw [f]
        exact suma (c.sitios i) (h i)
      _ = _ := by rw [sum_neg_distrib,c.cuenta,pow_succ];ring

end CodexBCuatroEntradasDeCadaBloque
#print axioms CodexBCuatroEntradasDeCadaBloque.cuatro_ramas
#print axioms CodexBCuatroEntradasDeCadaBloque.regla
#print axioms CodexBCuatroEntradasDeCadaBloque.suma
#print axioms CodexBCuatroEntradasDeCadaBloque.recorta
#print axioms CodexBCuatroEntradasDeCadaBloque.capas

