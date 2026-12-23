/* Maximum of a non-empty double array, with C's `>`: a NaN element never replaces the current
   maximum, and a NaN first element is never replaced. */
double arr_max_double(const double *a, int n) {
  double m = a[0];
  for (int i = 1; i < n; i++)
    if (a[i] > m) m = a[i];
  return m;
}
