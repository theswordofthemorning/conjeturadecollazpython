import ParesCriticos

/- Las 21 reglas que se comprueban en todas las ventanas.
   Los máximos locales permiten continuar con otra longitud. -/
namespace Visitas
open Salidas Reinicios Finset TablaCritica
noncomputable section
open scoped Classical

structure Regla where
  c : ℝ
  s : ℝ
  t : ℝ
  valida : TestMatriz.Fila c s t

def Regla.p (a : Regla) : ℝ := a.s-a.c

theorem Regla.positiva (a : Regla) : 0 < a.t := a.valida.tiempo
theorem Regla.sube (a : Regla) : 0 ≤ a.p := sub_nonneg.mpr a.valida.sube
theorem Regla.tope (a : Regla) : a.p * a.t ≤ 1/20 := a.valida.tope

def simple : Regla := ⟨1,1,1,TestMatriz.neutra⟩
def pronta : Regla := ⟨1,1026/1000,33/100,auxiliar⟩
def fila (i : ℕ) : Regla :=
  if h : i<19 then ⟨C i,C (i+1),Tasa (i+1),(paso h).1⟩ else simple

def reglas := insert pronta (insert simple ((range 19).image fila))

def Lee (a : Regla) (m L q y : ℕ) : Prop :=
  a.p * q - d*m/a.t ≤ (ceros q y:ℝ) - a.c * perdida q y ∧
  (Pico L q y → a.p * L - d*m/a.t ≤ (ceros q y:ℝ) - a.c * perdida q y)

def Ventana (m L y : ℕ) : Prop :=
  ∀ a∈reglas, ∀ q≤L, Lee a m L q y

def Regular (m x : ℕ) : Prop :=
  ∀ b≤19*m, Record b x → 0 ≤ ancho m b x → Ventana m (largo m b x) (iterar b x)

variable {m x b q L i j : ℕ}

theorem sin_corte (w : Ventana m L x) (h : q≤L) :
    -(d*m) ≤ saldo q x := by
  have p := (w simple (by simp [reglas]) q h).1
  simpa only [Regla.p,simple,sub_self,zero_mul,zero_sub,div_one,one_mul,saldo] using p

theorem corto (w : Ventana m L x) (h : q≤L) :
    26/1000*(q:ℝ)-d*m/(33/100) ≤ saldo q x := by
  have p := (w pronta (by simp [reglas]) q h).1
  change (1026/1000-1)*(q:ℝ)-d*m/(33/100) ≤ (ceros q x:ℝ) - 1*perdida q x at p
  unfold saldo
  linarith only [p]

theorem primer_corte (w : Ventana m L x) (h : Pico L q x) :
    26/1000*(L:ℝ)-d*m/(33/100) ≤ saldo q x := by
  have p := (w pronta (by simp [reglas]) q h.1).2 h
  change (1026/1000-1)*(L:ℝ)-d*m/(33/100) ≤ (ceros q x:ℝ) - 1*perdida q x at p
  unfold saldo
  linarith only [p]

theorem larga (w : Ventana m (largo m b x) (iterar b x))
    (h : Pico (largo m b x) q (iterar b x)) (e : i<19) :
    (C (i+1)-C i)*ancho m b x - d*m/Tasa (i+1) - 1 ≤
      (ceros q (iterar b x):ℝ) - C i * perdida q (iterar b x) := by
  have p : fila i ∈ reglas := mem_insert_of_mem (mem_insert_of_mem
    (mem_image.mpr ⟨i,mem_range.mpr e,rfl⟩))
  have v := (w _ p q h.1).2 h
  simp only [Regla.p,fila,e,↓reduceDIte] at v
  have g := (paso e).1.sube
  have l := (paso e).2.1
  have a : ancho m b x ≤ (largo m b x:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have t := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr g)
  linarith only [t,l,v]

def Objetivo (m i b j x : ℕ) : Prop :=
  (C i-1)*ancho m b x - R i*m - 500 - i ≤ saldo j (iterar b x)

theorem terminal (c : perdida (b+j) x ≤ (m:ℝ)+500)
    (e : i=0 ∨ ancho m b x ≤ 0) : Objetivo m i b j x := by
  rw [junta] at c
  have u : C i * ancho m b x ≤ 0 := by
    rcases e with e|e
    · rw [e,inicio.1,zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (positivo _) e
  have t := mul_nonneg (pagado i) (Nat.cast_nonneg (α:=ℝ) m)
  unfold Objetivo saldo ancho
  unfold ancho at u
  linarith only [u,c,t,Nat.cast_nonneg (α:=ℝ) (ceros j (iterar b x)),Nat.cast_nonneg (α:=ℝ) i]

theorem aplica (h : Pico (largo m b x) q (iterar b x))
    (w : Ventana m (largo m b x) (iterar b x)) (e : i<19)
    (v : Objetivo m i (b+q) j x) : Objetivo m (i+1) b (q+j) x := by
  have p := larga w h e
  have g := mul_le_mul_of_nonneg_right (paso e).2.2.1 (Nat.cast_nonneg (α:=ℝ) m)
  rw [add_mul,div_mul_eq_mul_div] at g
  rw [Objetivo,cambia,Salidas.sumar] at v
  rw [Objetivo,une_saldo,saldo,Nat.cast_succ]
  linarith only [v,p,g]

theorem pronto (h : Record b x) (w : Ventana m (largo m b x) (iterar b x)) (e : i<16)
    (g : 0≤ancho m b x) (v : j≤largo m b x) : Objetivo m (i+1) b j x := by
  obtain ⟨r,t⟩ := (paso (show i<19 by omega)).2.2.2 e
  have l := sin_corte w v
  have u := mul_le_mul_of_nonneg_right t g
  have a : ancho m b x ≤ m := sub_le_self _ (tope_record h)
  have f := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr r)
  unfold Objetivo
  linarith only [l,u,f,Nat.cast_nonneg (α:=ℝ) (i+1)]

end
end Visitas

#print axioms Visitas.sin_corte
#print axioms Visitas.primer_corte
#print axioms Visitas.larga
#print axioms Visitas.terminal
#print axioms Visitas.aplica
#print axioms Visitas.pronto
